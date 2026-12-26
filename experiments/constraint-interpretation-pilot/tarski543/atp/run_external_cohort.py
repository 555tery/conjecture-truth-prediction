import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from run import execute, obligations, input_problem, positive_units, AXIOM, e_proof_status

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidates", type=Path, required=True)
    parser.add_argument("--eprover", default="eprover")
    parser.add_argument("--budget", type=int, default=10)
    parser.add_argument("--out", type=Path, default=Path("external_cohort.json"))
    args = parser.parse_args()
    version_exit, version, _ = execute([args.eprover, "--version"], 5)
    raw = args.candidates.read_bytes()
    candidates = json.loads(raw)
    rows = []
    with tempfile.TemporaryDirectory() as d:
        for c in candidates:
            for label, eq in obligations(c).items():
                p = Path(d) / (c["id"] + "_" + label + ".p")
                p.write_text(input_problem(eq))
                code, transcript, elapsed = execute([args.eprover,"--auto","--tstp-format",
                                                     "--proof-object=1","--cpu-limit="+str(args.budget),str(p)],
                                                     args.budget+5)
                status = e_proof_status(code, transcript)
                proved = status == "PROVED_EXTERNAL"
                n = None
                if proved:
                    try:
                        n = len(positive_units(transcript))
                    except (ValueError, IndexError):
                        pass
                rows.append(dict(candidate=c["id"],obligation=label,status=status,
                                 proof_units=n,e_exit=code,e_seconds=elapsed,
                                 diagnostic=transcript[-2000:] if status == "TOOL_ERROR" else None))
    report = dict(candidate_sha256=hashlib.sha256(raw).hexdigest(),
                  e_version=version.strip(),e_version_exit=version_exit,e_cpu_limit=args.budget,
                  source=AXIOM,rows=rows,counts={s:sum(r["status"]==s for r in rows) for s in ["PROVED_EXTERNAL","UNKNOWN","TOOL_ERROR"]})
    args.out.write_text(json.dumps(report,indent=2)+"\n")
    print(report["counts"], flush=True)

if __name__ == "__main__":
    main()
