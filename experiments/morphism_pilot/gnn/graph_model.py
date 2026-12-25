import argparse
import copy
import gzip
import json
import math
import random
import statistics
import struct
from collections import OrderedDict
import time
from dataclasses import dataclass
from pathlib import Path

import torch
from torch import nn
from torch.nn import functional as F

NODE_DIM = 32
RELATIONS = 16
ROLE_START = 16
ROLE_COUNT = 3


@dataclass
class Graph:
    id: str
    family: str
    split: str
    x: torch.Tensor
    edges: torch.Tensor
    roles: torch.Tensor
    label: int | None


@dataclass
class Batch:
    x: torch.Tensor
    src: torch.Tensor
    dst: torch.Tensor
    relation: torch.Tensor
    graph: torch.Tensor
    roles: torch.Tensor
    count: int


def graph_from_record(record, allow_unlabeled=False):
    x = torch.tensor(record["nodes"], dtype=torch.float32)
    if x.ndim != 2 or x.shape[1] != NODE_DIM or x.shape[0] == 0:
        raise ValueError(f"{record['id']}: expected nonempty {NODE_DIM}-dimensional nodes")
    if not torch.isfinite(x).all():
        raise ValueError(f"{record['id']}: nonfinite features")
    role_bits = x[:, ROLE_START:ROLE_START + ROLE_COUNT]
    if not ((role_bits == 0) | (role_bits == 1)).all() or not (role_bits.sum(1) == 1).all():
        raise ValueError(f"{record['id']}: each node requires exactly one role")
    roles = role_bits.argmax(dim=1)
    raw_edges = record["edges"]
    if any(len(edge) != 3 or any(type(v) is not int for v in edge) for edge in raw_edges):
        raise ValueError(f"{record['id']}: malformed edge")
    edges = torch.tensor(raw_edges, dtype=torch.long).reshape(-1, 3)
    if edges.numel() and (
        edges[:, :2].min() < 0 or edges[:, :2].max() >= x.shape[0]
        or edges[:, 2].min() < 0 or edges[:, 2].max() >= RELATIONS
    ):
        raise ValueError(f"{record['id']}: edge out of range")
    label = record.get("label")
    if label is None and not allow_unlabeled:
        raise ValueError(f"{record['id']}: binary verified labels required")
    if label is not None and label not in (0, 1):
        raise ValueError(f"{record['id']}: binary verified labels required")
    family = str(record.get("family", ""))
    split = str(record.get("split", "inference"))
    return Graph(str(record["id"]), family, split, x, edges, roles, None if label is None else int(label))


def load_graphs(path, allow_unlabeled=False):
    path = Path(path)
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as f:
        if path.name.endswith((".jsonl", ".jsonl.gz")):
            graphs = [graph_from_record(json.loads(line), allow_unlabeled)
                      for line in f if line.strip()]
        else:
            try:
                records = json.load(f)
            except json.JSONDecodeError:
                f.seek(0)
                graphs = [graph_from_record(json.loads(line), allow_unlabeled)
                          for line in f if line.strip()]
            else:
                if isinstance(records, dict):
                    records = records["records"] if "records" in records else [records]
                if not isinstance(records, list):
                    raise ValueError("malformed graph dataset")
                graphs = [graph_from_record(r, allow_unlabeled) for r in records]
    if not graphs:
        raise ValueError("empty graph dataset")
    ids = [g.id for g in graphs]
    if len(set(ids)) != len(ids):
        raise ValueError("duplicate graph ids")
    return graphs


def split_graphs(graphs):
    if any(g.label is None or not g.family for g in graphs):
        raise ValueError("training requires verified labels and families")
    groups = {s: [g for g in graphs if g.split == s] for s in ("train", "validation", "test")}
    if sum(map(len, groups.values())) != len(graphs) or not all(groups.values()):
        raise ValueError("nonempty train/validation/test splits required")
    fam = {s: {g.family for g in gs} for s, gs in groups.items()}
    for a, b in (("train", "validation"), ("train", "test"), ("validation", "test")):
        if fam[a] & fam[b]:
            raise ValueError(f"family leakage between {a} and {b}: {sorted(fam[a] & fam[b])}")
    return groups


def collate(graphs):
    if not graphs:
        raise ValueError("empty batch")
    xs, src, dst, rel, graph_id, roles = [], [], [], [], [], []
    offset = 0
    for i, g in enumerate(graphs):
        n = g.x.shape[0]
        xs.append(g.x)
        roles.append(g.roles)
        graph_id.append(torch.full((n,), i, dtype=torch.long))
        e = g.edges
        src.append(e[:, 0] + offset)
        dst.append(e[:, 1] + offset)
        rel.append(e[:, 2])
        offset += n
    s, d, r = torch.cat(src), torch.cat(dst), torch.cat(rel)
    return Batch(
        torch.cat(xs), torch.cat((s, d)), torch.cat((d, s)), torch.cat((r, r + RELATIONS)),
        torch.cat(graph_id), torch.cat(roles), len(graphs)
    )


def batches(graphs, batch_size, max_nodes=16000, shuffle=False, seed=0):
    order = list(range(len(graphs)))
    if shuffle:
        random.Random(seed).shuffle(order)
    group, size = [], 0
    for i in order:
        g = graphs[i]
        n = g.x.shape[0]
        if group and (len(group) >= batch_size or size + n > max_nodes):
            yield group
            group, size = [], 0
        group.append(g)
        size += n
    if group:
        yield group


def train_normalization(graphs):
    n = 0
    total = torch.zeros(NODE_DIM, dtype=torch.float64)
    squares = torch.zeros_like(total)
    for g in graphs:
        x = g.x.double()
        n += x.shape[0]
        total += x.sum(0)
        squares += x.square().sum(0)
    mean = total / n
    std = (squares / n - mean.square()).clamp_min(0).sqrt()
    std = torch.where(std > 1e-6, std, torch.ones_like(std))
    return mean.float(), std.float()


class TypedLayer(nn.Module):
    def __init__(self, hidden, dropout):
        super().__init__()
        self.message = nn.Linear(hidden, hidden, bias=False)
        self.relation_gain = nn.Embedding(RELATIONS * 2, hidden)
        self.relation_bias = nn.Embedding(RELATIONS * 2, hidden)
        nn.init.normal_(self.relation_gain.weight, std=0.1)
        nn.init.zeros_(self.relation_bias.weight)
        self.update = nn.Linear(hidden * 2, hidden)
        self.norm = nn.LayerNorm(hidden)
        self.dropout = nn.Dropout(dropout)

    def forward(self, h, src, dst, relation, degree):
        msg = self.message(h)[src]
        msg = msg * (1 + torch.tanh(self.relation_gain(relation))) + self.relation_bias(relation)
        agg = torch.zeros_like(h).index_add_(0, dst, msg) / degree
        update = F.gelu(self.update(torch.cat((h, agg), dim=-1)))
        return self.norm(h + self.dropout(update))


def invariant_pool(h, group, count):
    width = h.shape[1]
    sizes = h.new_zeros(count).index_add_(0, group, h.new_ones(h.shape[0]))
    sums = h.new_zeros((count, width)).index_add_(0, group, h)
    means = sums / sizes.clamp_min(1).unsqueeze(1)
    maxima = h.new_full((count, width), -torch.inf)
    maxima.scatter_reduce_(0, group[:, None].expand(-1, width), h, reduce="amax", include_self=True)
    maxima = torch.where(torch.isfinite(maxima), maxima, torch.zeros_like(maxima))
    return torch.cat((means, maxima), dim=1), sizes


class GraphModel(nn.Module):
    def __init__(self, hidden=64, layers=3, dropout=0.10):
        super().__init__()
        if layers < 0:
            raise ValueError("nonnegative message-passing layer count required")
        self.config = {"hidden": hidden, "layers": layers, "dropout": dropout}
        self.register_buffer("feature_mean", torch.zeros(NODE_DIM))
        self.register_buffer("feature_std", torch.ones(NODE_DIM))
        self.encoder = nn.Sequential(nn.Linear(NODE_DIM, hidden), nn.GELU(), nn.LayerNorm(hidden))
        self.layers = nn.ModuleList(TypedLayer(hidden, dropout) for _ in range(layers))
        self.head = nn.Sequential(
            nn.Linear(12 * hidden + 4 + RELATIONS * 2, 2 * hidden), nn.GELU(), nn.Dropout(dropout),
            nn.Linear(2 * hidden, hidden), nn.GELU(), nn.Linear(hidden, 1)
        )

    def set_normalization(self, mean, std):
        with torch.no_grad():
            self.feature_mean.copy_(mean)
            self.feature_std.copy_(std)

    def forward(self, b):
        h = self.encoder((b.x - self.feature_mean) / self.feature_std)
        degree = h.new_zeros(h.shape[0]).index_add_(0, b.dst, h.new_ones(b.dst.shape[0]))
        degree = degree.clamp_min(1).unsqueeze(1)
        for layer in self.layers:
            h = layer(h, b.src, b.dst, b.relation, degree)
        role, sizes = invariant_pool(h, b.graph * ROLE_COUNT + b.roles, b.count * ROLE_COUNT)
        role = role.reshape(b.count, ROLE_COUNT, -1)
        sizes = sizes.reshape(b.count, ROLE_COUNT)
        source, target, mapping = role.unbind(dim=1)
        globally, counts = invariant_pool(h, b.graph, b.count)
        edge_group = b.graph[b.src] * (RELATIONS * 2) + b.relation
        relation_hist = h.new_zeros(b.count * RELATIONS * 2).index_add_(0, edge_group, h.new_ones(edge_group.shape[0]))
        relation_hist = torch.log1p(relation_hist.reshape(b.count, RELATIONS * 2))
        features = torch.cat(
            (source, target, mapping, (source - target).abs(), source * target, globally,
             torch.log1p(sizes), torch.log1p(counts).unsqueeze(1), relation_hist), dim=1
        )
        return self.head(features).squeeze(1)


def metrics(labels, scores):
    if len(labels) != len(scores) or not labels:
        raise ValueError("nonempty aligned labels and scores required")
    ordered = sorted(zip(scores, labels), key=lambda x: -x[0])
    positives = sum(labels)
    negatives = len(labels) - positives
    tp = fp = 0
    roc = ap = 0.0
    i = 0
    while i < len(ordered):
        j = i + 1
        while j < len(ordered) and ordered[j][0] == ordered[i][0]:
            j += 1
        gain = sum(y for _, y in ordered[i:j])
        new_tp = tp + gain
        new_fp = fp + j - i - gain
        if positives and negatives:
            roc += (new_fp - fp) * (new_tp + tp) / (2 * positives * negatives)
        if positives:
            ap += gain / positives * new_tp / (new_tp + new_fp)
        tp, fp, i = new_tp, new_fp, j
    eps = 1e-7
    loss = -sum(y * math.log(max(eps, p)) + (1-y) * math.log(max(eps, 1-p)) for y, p in zip(labels, scores)) / len(labels)
    accuracy = sum((p >= .5) == bool(y) for y, p in zip(labels, scores)) / len(labels)
    return {
        "count": len(labels), "positives": positives, "negatives": negatives,
        "roc_auc": roc if positives and negatives else None,
        "average_precision": ap if positives else None,
        "accuracy_at_half": accuracy, "log_loss": loss,
        "brier": sum((p-y)**2 for p, y in zip(scores, labels)) / len(labels)
    }


def graph_cache_key(g):
    flat = g.x.reshape(-1).tolist()
    values = struct.pack("<" + str(len(flat)) + "f", *flat)
    edges = tuple(sorted(tuple(e) for e in g.edges.tolist()))
    return g.x.shape[0], values, edges


class FrontierRanker:
    def __init__(self, model, batch_size=32, max_nodes=16000, cache_capacity=0):
        if batch_size < 1 or max_nodes < 1 or cache_capacity < 0:
            raise ValueError("invalid ranking bounds")
        self.model = model.eval()
        self.batch_size = batch_size
        self.max_nodes = max_nodes
        self.cache_capacity = cache_capacity
        self.cache = OrderedDict()

    @torch.no_grad()
    def score_frontier(self, graphs):
        start = time.perf_counter()
        scores = [None] * len(graphs)
        pending = []
        duplicate = {}
        cache_hits = duplicate_hits = 0
        for i, g in enumerate(graphs):
            if not self.cache_capacity:
                pending.append((g, None, [i]))
                continue
            key = graph_cache_key(g)
            if key in self.cache:
                scores[i] = self.cache[key]
                self.cache.move_to_end(key)
                cache_hits += 1
            elif key in duplicate:
                duplicate[key].append(i)
                duplicate_hits += 1
            else:
                ids = [i]
                duplicate[key] = ids
                pending.append((g, key, ids))
        lookup_ms = (time.perf_counter() - start) * 1000
        score_start = time.perf_counter()
        unique_graphs = [g for g, _, _ in pending]
        offset = 0
        batch_count = 0
        for chunk in batches(unique_graphs, self.batch_size, self.max_nodes):
            ps = self.model(collate(chunk)).sigmoid().tolist()
            batch_count += 1
            for score, (_, key, ids) in zip(ps, pending[offset:offset + len(chunk)]):
                for i in ids:
                    scores[i] = score
                if key is not None:
                    self.cache[key] = score
                    self.cache.move_to_end(key)
                    if len(self.cache) > self.cache_capacity:
                        self.cache.popitem(last=False)
            offset += len(chunk)
        inference_ms = (time.perf_counter() - score_start) * 1000
        total_ms = (time.perf_counter() - start) * 1000
        if any(s is None or not math.isfinite(s) for s in scores):
            raise RuntimeError("nonfinite or missing ranking scores")
        return scores, {"frontier_size": len(graphs), "model_scored": len(pending),
                        "batches": batch_count, "cache_capacity": self.cache_capacity,
                        "cache_entries": len(self.cache), "cache_hits": cache_hits,
                        "duplicate_hits": duplicate_hits, "cache_lookup_ms": lookup_ms,
                        "model_scoring_ms": inference_ms, "total_ms": total_ms,
                        "ms_per_candidate": total_ms / len(graphs) if graphs else 0.}

    def rank_frontier(self, graphs):
        scores, timing = self.score_frontier(graphs)
        ordered = sorted(range(len(graphs)), key=lambda i: -scores[i])
        return [(graphs[i].id, scores[i]) for i in ordered], timing


@torch.no_grad()
def evaluate(model, graphs, batch_size=32, max_nodes=16000):
    if not graphs or any(g.label is None for g in graphs):
        raise ValueError("evaluation requires verified binary labels")
    scores, timing = FrontierRanker(model, batch_size, max_nodes).score_frontier(graphs)
    predictions = [{"id": g.id, "family": g.family, "split": g.split, "label": g.label, "score": s}
                   for g, s in zip(graphs, scores)]
    result = metrics([g.label for g in graphs], scores)
    result["scoring_ms_total"] = timing["total_ms"]
    result["scoring_ms_per_graph_batched"] = timing["ms_per_candidate"]
    return result, predictions


@torch.no_grad()
def latency(model, graphs, repeats=3, sample_limit=64):
    model.eval()
    subset = graphs[:sample_limit]
    for g in subset[:3]:
        model(collate([g]))
    durations = []
    for _ in range(repeats):
        for g in subset:
            t = time.perf_counter()
            model(collate([g])).sigmoid()
            durations.append((time.perf_counter() - t) * 1000)
    ordered = sorted(durations)
    return {"sample_graphs": len(subset), "repeats": repeats,
            "p50_ms_single_graph": statistics.median(ordered),
            "p95_ms_single_graph": ordered[math.ceil(.95 * len(ordered)) - 1],
            "mean_ms_single_graph": statistics.mean(ordered)}


def train_model(groups, hidden=64, layers=3, dropout=0.10, epochs=30, batch_size=32,
                max_nodes=16000, lr=1e-3, seed=17, patience=8):
    if epochs < 1 or batch_size < 1 or max_nodes < 1 or patience < 1:
        raise ValueError("positive training bounds required")
    torch.manual_seed(seed)
    random.seed(seed)
    torch.use_deterministic_algorithms(True)
    train = groups["train"]
    validation = groups["validation"]
    positives = sum(g.label for g in train)
    negatives = len(train) - positives
    if positives == 0 or negatives == 0:
        raise ValueError("training requires both verified classes")
    model = GraphModel(hidden, layers, dropout)
    model.set_normalization(*train_normalization(train))
    weight = torch.tensor(negatives / positives)
    optim = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    best = None
    best_state = None
    history = []
    t0 = time.perf_counter()
    for epoch in range(1, epochs + 1):
        model.train()
        loss_sum = 0.0
        for chunk in batches(train, batch_size, max_nodes, True, seed + epoch):
            b = collate(chunk)
            optim.zero_grad(set_to_none=True)
            logits = model(b)
            y = torch.tensor([g.label for g in chunk], dtype=torch.float32)
            loss = F.binary_cross_entropy_with_logits(logits, y, pos_weight=weight)
            loss.backward()
            nn.utils.clip_grad_norm_(model.parameters(), 5.)
            optim.step()
            loss_sum += float(loss.detach()) * len(chunk)
        valid, _ = evaluate(model, validation, batch_size, max_nodes)
        history.append({"epoch": epoch, "train_weighted_bce": loss_sum / len(train),
                        "validation": valid})
        ap = valid["average_precision"]
        key = (ap if ap is not None and valid["negatives"] else 0., -valid["log_loss"])
        if best is None or key > best:
            best, best_state = key, copy.deepcopy(model.state_dict())
            best_epoch = epoch
        if epoch - best_epoch >= patience:
            break
    model.load_state_dict(best_state)
    return model, {"seed": seed, "best_epoch": best_epoch, "training_ms": (time.perf_counter()-t0)*1000,
                   "train_class_counts": {"positive": positives, "negative": negatives},
                   "positive_loss_weight": float(weight), "history": history}


def save_model(model, path):
    torch.save({"config": model.config, "state_dict": model.state_dict()}, path)


def load_model(path):
    saved = torch.load(path, map_location="cpu", weights_only=True)
    model = GraphModel(**saved["config"])
    model.load_state_dict(saved["state_dict"])
    return model.eval()


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def write_predictions(path, predictions):
    Path(path).write_text("".join(json.dumps(p, allow_nan=False) + "\n" for p in predictions), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description="Typed graph ranker; score only, never prune")
    parser.add_argument("--threads", type=int, default=2)
    sub = parser.add_subparsers(dest="command", required=True)
    fit = sub.add_parser("train")
    fit.add_argument("dataset")
    fit.add_argument("--output", required=True)
    fit.add_argument("--hidden", type=int, default=64)
    fit.add_argument("--layers", type=int, default=3)
    fit.add_argument("--dropout", type=float, default=.10)
    fit.add_argument("--epochs", type=int, default=30)
    fit.add_argument("--batch-size", type=int, default=32)
    fit.add_argument("--max-nodes", type=int, default=16000)
    fit.add_argument("--lr", type=float, default=1e-3)
    fit.add_argument("--seed", type=int, default=17)
    fit.add_argument("--patience", type=int, default=8)
    pred = sub.add_parser("predict")
    pred.add_argument("dataset")
    pred.add_argument("checkpoint")
    pred.add_argument("--output", required=True)
    pred.add_argument("--split", choices=["train", "validation", "test", "inference", "all"], default="all")
    pred.add_argument("--cache-capacity", type=int, default=0)
    pred.add_argument("--verifier-ms", type=float, default=None)
    pred.add_argument("--batch-size", type=int, default=32)
    pred.add_argument("--max-nodes", type=int, default=16000)
    args = parser.parse_args()
    torch.set_num_threads(args.threads)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    graphs = load_graphs(args.dataset, allow_unlabeled=args.command == "predict")
    out = Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    if args.command == "train":
        groups = split_graphs(graphs)
        model, training = train_model(
            groups, args.hidden, args.layers, args.dropout, args.epochs, args.batch_size,
            args.max_nodes, args.lr, args.seed, args.patience
        )
        save_model(model, out / "checkpoint.pt")
        report = {"architecture": model.config, "torch_version": torch.__version__,
                  "scoreSemantics": "weighted-BCE sigmoid ranking score; not calibrated probability",
                  "normalization": "training nodes only", "training": training, "splits": {}}
        predictions = []
        for split, group in groups.items():
            report["splits"][split], pred = evaluate(model, group, args.batch_size, args.max_nodes)
            report["splits"][split]["families"] = sorted({g.family for g in group})
            predictions.extend(pred)
        report["latencyTest"] = latency(model, groups["test"])
    else:
        start = time.perf_counter()
        model = load_model(args.checkpoint)
        load_ms = (time.perf_counter() - start) * 1000
        selected = graphs if args.split == "all" else [g for g in graphs if g.split == args.split]
        if not selected:
            raise ValueError("empty requested inference split")
        ranker = FrontierRanker(model, args.batch_size, args.max_nodes, args.cache_capacity)
        scores, timing = ranker.score_frontier(selected)
        order = sorted(range(len(selected)), key=lambda i: -scores[i])
        predictions = [{"id": selected[i].id, "family": selected[i].family,
                        "split": selected[i].split, "score": scores[i], "rank": rank+1,
                        **({"label": selected[i].label} if selected[i].label is not None else {})}
                       for rank, i in enumerate(order)]
        labeled = [(g.label, s) for g, s in zip(selected, scores) if g.label is not None]
        report = {"checkpoint_load_ms": load_ms, "cold_frontier": timing,
                  "metrics": metrics(*zip(*labeled)) if labeled else None,
                  "unlabeled": len(selected) - len(labeled), "latency": latency(model, selected),
                  "scoreSemantics": "ranking score, never a proof or hard prune"}
        if args.cache_capacity:
            warm_scores, report["warm_frontier"] = ranker.score_frontier(selected)
            report["max_cold_warm_score_delta"] = max(abs(a-b) for a,b in zip(scores,warm_scores))
        if args.verifier_ms is not None:
            if args.verifier_ms <= 0 or not math.isfinite(args.verifier_ms):
                raise ValueError("positive finite verifier latency required")
            report["costCrossover"] = {"assumed_verifier_ms": args.verifier_ms,
                "checks_to_save_to_break_even": math.ceil(timing["total_ms"] / args.verifier_ms),
                "including_checkpoint_load_checks_to_save": math.ceil((load_ms + timing["total_ms"]) / args.verifier_ms)}
    write_json(out / "report.json", report)
    write_predictions(out / "predictions.jsonl", predictions)
    print(json.dumps({"output": str(out), "graphs": len(predictions)}, allow_nan=False))


if __name__ == "__main__":
    main()
