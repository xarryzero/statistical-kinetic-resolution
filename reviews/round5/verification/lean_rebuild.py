"""Clean project rebuild and shared-cache transitive kernel audit for Round 5.

Requires lean.exe (or lean), the matching mathlib Git checkout with its olean
cache, and a new/empty project object directory. No existing project olean is used.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "lean"))
from replay import scan

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    if p.returncode:
        raise RuntimeError(f"{args[0]} ({p.returncode})\n{p.stdout}")
    return p.stdout

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("lean", "mathlib", "objects", "evidence"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    exe, lib, out, ev = (getattr(args,k).resolve() for k in ("lean","mathlib","objects","evidence"))
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("The object directory must be empty.")
    ev.mkdir(parents=True, exist_ok=True)
    src = ROOT / "lean"
    version = run([exe, "--version"], src).strip()
    toolchain = (src / "lean-toolchain").read_text().strip()
    if toolchain.split(":v")[-1]+"," not in version:
        raise ValueError("Toolchain mismatch")
    lock = json.loads((src / "lake-manifest.json").read_text())
    dirs = []
    print("Toolchain", toolchain, version,"; empty project object directory verified.", flush=True)
    for entry in lock["packages"]:
        p = lib if entry["name"] == "mathlib" else lib / ".lake/packages" / entry["name"]
        head = run(["git", "-C", p, "rev-parse", "HEAD"], src).strip()
        assert head == entry["rev"], (entry["name"],head)
        tracked = run(["git","-C",p,"status","--porcelain","--untracked-files=no"],src)
        if tracked.strip():
            raise ValueError(f"Dirty pinned dependency {p}: "+tracked)
        print("PIN",entry["name"],head,flush=True)
        build = p / ".lake/build/lib/lean"
        if build.is_dir(): dirs.append(build)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,*dirs])))
    sources,graph = scan()
    timer=time.monotonic()
    sched=TopologicalSorter(graph)
    sched.prepare()
    records={}
    def compile_project(name):
        start=time.monotonic()
        path=sources[name]
        h=digest(path)
        obj=out/(name+".olean")
        reply=run([exe,"-DwarningAsError=true","-o",obj,path.name],src,env)
        assert digest(path)==h
        return {"source_sha256":h,"object_sha256":digest(obj),
                "seconds":round(time.monotonic()-start,2),"messages":reply.strip()}
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        active={}
        while sched.is_active():
            for name in sched.get_ready(): active[pool.submit(compile_project,name)]=name
            for f in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
                name=active.pop(f)
                records[name]=f.result()
                print("PASS",name,records[name]["seconds"],flush=True)
                sched.done(name)
    (ev/"lean-build.json").write_text(json.dumps(dict(sorted(records.items())),indent=1)+"\n",encoding="utf8")
    audit_template=(HERE/"kernel-union.lean.in").read_text(encoding="utf8")
    for scope,modules in [("project",sorted(sources)),("supplement",["EndpointNormalization"])]:
        if scope=="supplement":
            source=ROOT/"reviews/round4/endpoint-normalization/EndpointNormalization.lean"
            print("SUPPLEMENT",source.name,digest(source),flush=True)
            print(run([exe,"-DwarningAsError=true","-o",out/"EndpointNormalization.olean",source.name],source.parent,env))
        program="\n".join("import "+m for m in modules)+"\n"+audit_template.replace("@@MODULES@@", ", ".join("`"+m for m in modules))
        audit=out/("Audit"+scope+".lean")
        audit.write_text(program,encoding="utf8")
        report=run([exe,"-DwarningAsError=true",audit.name],out,env)
        (ev/("lean-"+scope+"-kernel.log")).write_text(report,encoding="utf8")
        counts=re.findall(r"ROOT\|([^|\r\n]+)\|([^\r\n]+)",report)
        summary=re.search(r"COUNT\|(\d+)",report)
        assert summary and int(summary[1])==len(counts) and len(set(counts))==len(counts)>0
        assert "SAFE_AXIOMS|[]" in report and set(re.search(r"AXIOM_UNION\|\[([^\]]*)\]",report)[1].split(", "))=={"propext","Classical.choice","Quot.sound"}
        print(scope,len(modules),"modules",len(counts),"kernel theorems;",re.search(r"AXIOM_UNION\|[^\n]+",report)[0],flush=True)
    print("PASS wall time",round(time.monotonic()-timer,1),"seconds",flush=True)

if __name__=="__main__":
    main()
