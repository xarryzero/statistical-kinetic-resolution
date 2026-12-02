"""Replay the scientific computations in a temporary directory without modifying the archive."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import platform


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir",type=Path,required=True,help="Kaye data cache; missing MAT files are fetched at the pinned revision")
    ap.add_argument("--log",type=Path)
    args=ap.parse_args()
    root=Path(__file__).resolve().parent
    scripts=["computations/high_order.py","computations/contact_realization.py","computations/correlated_cubic.py",
             "computations/plot_transition.py","applications/synthetic/synthetic_gaussian.py",
             "reviews/check_statistics.py","applications/optics.py","applications/optics_joint.py","applications/optics_hypergeom.py"]
    env=os.environ.copy()
    env["PYTHONUTF8"]="1"
    import numpy,scipy,reportlab
    report=dict(python=platform.python_version(),platform=platform.platform(),numpy=numpy.__version__,
                scipy=scipy.__version__,reportlab=reportlab.Version,runs=[])
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for s in scripts:
            loc=work/s
            loc.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(root/s,loc)
        for s in scripts:
            cmd=[sys.executable,str(work/s)]
            if s.startswith("applications/optics"):
                cmd+=["--source-dir",str(args.source_dir.resolve())]
            proc=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
            print(s,proc.returncode,flush=True)
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            report["runs"].append(dict(script=s,returncode=proc.returncode,output=proc.stdout.strip()))
        records=[]
        for f in sorted(work.rglob("*")):
            if f.suffix not in (".json",".csv",".pdf"): continue
            rel=f.relative_to(work)
            stored=root/rel
            b=stored.read_bytes() if stored.is_file() else None
            fresh=f.read_bytes()
            if b is None:
                expected=json.loads((root/"applications/optical-output-digests.json").read_text())[rel.as_posix()]
                byte_match=hashlib.sha256(fresh).hexdigest()==expected
            else:
                byte_match=b==fresh
            # Windows and Unix may serialize CSV and normalized text with different line endings.
            text_match=None if f.suffix==".pdf" else (byte_match if b is None else b.decode("utf-8-sig").splitlines()==fresh.decode("utf-8-sig").splitlines())
            records.append(dict(file=rel.as_posix(),same_bytes=byte_match,same_text=text_match,
                                replay_sha256=hashlib.sha256(fresh).hexdigest()))
        report["outputs"]=records
        print("Replay outputs",len(records),"byte-identical",sum(row["same_bytes"] for row in records))
    if args.log: args.log.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()

