import gzip
import json
import random
import tempfile
import unittest
from pathlib import Path

import torch

from graph_model import (FrontierRanker, GraphModel, collate, evaluate, graph_from_record, load_graphs,
                         load_model, metrics, save_model, split_graphs, train_model,
                         train_normalization)


def node(tag, side, val=0.):
    x = [0.] * 32
    x[tag] = 1.
    x[16 + side] = 1.
    x[25] = val
    return x


def record(i, family, split, label):
    return {"id": f"{split}-{i}", "family": family, "split": split,
            "nodes": [node(2, 0), node(2, 1), node(6, 2), node(4, 1, i % 3)],
            "edges": [[2, 0, 11], [2, 3, 12], [3, 1, 14 if label else 5]],
            "label": label}


def permute(r, permutation):
    new_index = {old: new for new, old in enumerate(permutation)}
    edges = [[new_index[a], new_index[b], t] for a, b, t in r["edges"]]
    return {**r, "nodes": [r["nodes"][i] for i in permutation], "edges": list(reversed(edges))}


class GraphModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        torch.set_num_threads(1)
        torch.manual_seed(7)
        torch.use_deterministic_algorithms(True)

    def test_permutation_and_batch_invariance(self):
        model = GraphModel(hidden=16, layers=3, dropout=0).eval()
        r = record(0, "family", "test", 1)
        p = permute(r, [3, 1, 0, 2])
        g, gp = graph_from_record(r), graph_from_record(p)
        with torch.no_grad():
            a = model(collate([g]))[0]
            b = model(collate([gp]))[0]
            c = model(collate([g, gp]))
        torch.testing.assert_close(a, b, atol=1e-6, rtol=1e-5)
        torch.testing.assert_close(c, a.expand(2), atol=1e-6, rtol=1e-5)

    def test_unlabeled_frontier_and_cache(self):
        model = GraphModel(hidden=16, layers=3, dropout=0).eval()
        base = record(0, "family", "test", 1)
        changed = {**base, "id": "changed", "family": "other", "split": "train", "label": 0}
        unseen = {**base, "id": "unlabeled"}
        del unseen["label"], unseen["family"], unseen["split"]
        g = graph_from_record(base)
        h = graph_from_record(changed)
        u = graph_from_record(unseen, allow_unlabeled=True)
        self.assertIsNone(u.label)
        self.assertFalse(hasattr(collate([u]), "y"))
        with self.assertRaises(ValueError):
            graph_from_record(unseen)
        with self.assertRaises(ValueError):
            evaluate(model, [u])
        cached = FrontierRanker(model, batch_size=3, cache_capacity=10)
        scores, cold = cached.score_frontier([g, h, u])
        self.assertEqual(cold["model_scored"], 1)
        self.assertEqual(cold["duplicate_hits"], 2)
        replay, warm = cached.score_frontier([u, h, g])
        self.assertEqual(warm["cache_hits"], 3)
        self.assertEqual(warm["model_scored"], 0)
        self.assertEqual(scores, replay)
        fresh, _ = FrontierRanker(model, batch_size=3).score_frontier([g, h, u])
        torch.testing.assert_close(torch.tensor(fresh), torch.tensor(scores), atol=1e-6, rtol=1e-5)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "frontier.jsonl.gz"
            with gzip.open(path, "wt", encoding="utf-8") as f:
                f.write(json.dumps(unseen)+"\\n")
            self.assertIsNone(load_graphs(path, allow_unlabeled=True)[0].label)

    def test_sparse_role_and_empty_edges(self):
        r = record(0, "family", "test", 0)
        r["nodes"], r["edges"] = r["nodes"][:2], []
        model = GraphModel(hidden=8, layers=3, dropout=0)
        result = model(collate([graph_from_record(r)]))
        self.assertTrue(torch.isfinite(result).all())
        result.sum().backward()

    def test_metrics_and_leak_detection(self):
        self.assertAlmostEqual(metrics([1, 0], [.8, .2])["roc_auc"], 1.)
        self.assertAlmostEqual(metrics([1, 0], [.5, .5])["roc_auc"], .5)
        self.assertAlmostEqual(metrics([1, 0], [.5, .5])["average_precision"], .5)
        self.assertIsNone(metrics([1, 1], [.5, .5])["roc_auc"])
        graphs = [graph_from_record(record(i, "same", split, i % 2))
                  for i, split in enumerate(("train", "validation", "test"))]
        with self.assertRaisesRegex(ValueError, "family leakage"):
            split_graphs(graphs)

    def test_training_checkpoint_and_train_only_normalization(self):
        rows = [record(i, split+"-family", split, i % 2)
                for split, n in (("train", 24), ("validation", 8), ("test", 8)) for i in range(n)]
        rows[-1]["nodes"][0][25] = 100000.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "data.jsonl"
            path.write_text("\n".join(json.dumps(r) for r in rows), encoding="utf-8")
            groups = split_graphs(load_graphs(path))
            mean, std = train_normalization(groups["train"])
            self.assertLess(float(mean[25]), 1.)
            model, hist = train_model(groups, hidden=16, layers=3, dropout=0., epochs=20,
                                      batch_size=8, lr=.004, seed=3, patience=8)
            self.assertLess(hist["history"][-1]["train_weighted_bce"],
                            hist["history"][0]["train_weighted_bce"])
            self.assertGreaterEqual(evaluate(model, groups["validation"])[0]["roc_auc"], .95)
            torch.testing.assert_close(model.feature_mean, mean)
            torch.testing.assert_close(model.feature_std, std)
            checkpoint = Path(tmp) / "model.pt"
            save_model(model, checkpoint)
            restored = load_model(checkpoint)
            b = collate(groups["validation"])
            with torch.no_grad():
                torch.testing.assert_close(model.eval()(b), restored(b))


if __name__ == "__main__":
    unittest.main()
