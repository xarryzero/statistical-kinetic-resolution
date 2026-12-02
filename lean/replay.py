"""Compile project sources into fresh objects and audit kernel-declaration dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(argv, cwd, env):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def scan():
    sources = {p.stem: p for p in sorted(ROOT.glob("*.lean"))}
    graph = {}
    for name, path in sources.items():
        content = path.read_text(encoding="utf-8-sig")
        imports = re.findall(r"(?m)^import\s+([\w.]+)", content)
        graph[name] = [m for m in imports if m in sources]
        external = [m for m in imports if m not in sources and m.split(".")[0] not in ("Mathlib","Lean","Std","Init","Batteries","Aesop")]
        if external:
            raise ValueError(f"Unclassified imports in {name}: {external}")
        if re.search(r"(?m)^\s*(?:private\s+)?(?:axiom|opaque)\s+|\b(?:sorry|admit|native_decide|implemented_by)\b",content):
            raise ValueError(f"Prohibited declaration or tactic in {name}")
    return sources,graph


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",required=True,type=Path)
    parser.add_argument("--mathlib",required=True,type=Path)
    parser.add_argument("--log",required=True,type=Path)
    parser.add_argument("--graph",type=Path)
    parser.add_argument("--objects",type=Path,help="isolated checkpoint object directory; validated by transitive source and object digests")
    parser.add_argument("--jobs",type=int,default=3)
    args=parser.parse_args()
    sources,graph=scan()
    order=list(TopologicalSorter(graph).static_order())
    exe,mathlib=args.lean.resolve(),args.mathlib.resolve()
    env=os.environ.copy()
    version=run([exe,"--version"],ROOT,env).strip()
    pin=next(p["rev"] for p in json.loads((ROOT/"lake-manifest.json").read_text())["packages"] if p["name"]=="mathlib")
    head=run(["git","-C",mathlib,"rev-parse","HEAD"],ROOT,env).strip()
    if pin!=head or "version 4.19.0," not in version:
        raise RuntimeError(f"Toolchain mismatch: {version}, {head}")
    args.log.parent.mkdir(parents=True,exist_ok=True)
    if args.graph:
        args.graph.write_text(json.dumps(graph,indent=2)+"\n",encoding="utf-8")
    (ROOT/".lake").mkdir(exist_ok=True)
    if args.objects:
        args.objects.mkdir(parents=True,exist_ok=True)
    storage=nullcontext(args.objects.resolve()) if args.objects else tempfile.TemporaryDirectory(dir=ROOT/".lake",prefix="round3-audit-")
    with storage as tmp, args.log.open("w",encoding="utf-8") as log:
        def emit(s):
            print(s,file=log,flush=True)
        emit(f"{version}\nmathlib {head}\nFresh project objects; prebuilt mathlib and transitive libraries.")
        out=Path(tmp).resolve()
        env["LEAN_PATH"]=os.pathsep.join(map(str,[out,mathlib/".lake/build/lib/lean"]+[lib for p in sorted((mathlib/".lake/packages").iterdir()) if (lib:=p/".lake/build/lib/lean").is_dir()]))
        def sha(file):
            return hashlib.sha256(file.read_bytes()).hexdigest()
        scheduler=TopologicalSorter(graph)
        scheduler.prepare()
        keys={}
        def compile_one(module):
            digest=sha(sources[module])
            key=hashlib.sha256("|".join([version,head,digest]+[keys[m] for m in graph[module]]).encode()).hexdigest()
            obj=out/(module+".olean")
            stamp=out/(module+".json")
            then=time.monotonic()
            cached=stamp.is_file() and obj.is_file() and json.loads(stamp.read_text())==[key,sha(obj)]
            if not cached:
                run([exe,"-DwarningAsError=true","-o",obj,sources[module].name],ROOT,env)
                if sha(sources[module])!=digest:
                    raise RuntimeError("Source changed during compilation: "+module)
                stamp.write_text(json.dumps([key,sha(obj)]))
            return module,key,("REUSE" if cached else "PASS")+f" {module} {time.monotonic()-then:.2f}s SHA256 {digest}"
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while scheduler.is_active():
                batch=scheduler.get_ready()
                for module,key,line in pool.map(compile_one,batch):
                    keys[module]=key
                    emit(line)
                scheduler.done(*batch)
        program="\n".join("import "+m for m in order)+"\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\n"
        program+="private def selected : List Name := ["+", ".join("\x60"+m for m in order)+"]\n"
        program+="""
run_cmd do
  let env ← getEnv
  let mods := selected.toArray
  let mut seen := #[]
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if mods.contains m then
        let localDeps := ci.getUsedConstantsAsSet.toList.filter fun d =>
          match env.getModuleIdxFor? d with
          | some j => mods.contains (env.header.moduleNames[j.toNat]!)
          | none => false
        logInfo m!"EDGE|{m}|{n}|{String.intercalate "," (localDeps.map toString)}"
        match ci with
        | .axiomInfo ai => logInfo m!"AXIOM_DECL|{m}|{n}|unsafe={ai.isUnsafe}"
        | .thmInfo _ =>
          let axs ← collectAxioms n
          logInfo m!"AUDIT|{m}|{n}|{String.intercalate "," (axs.toList.map toString)}"
          if !seen.contains m then seen := seen.push m
        | _ => pure ()
  for m in mods do
    if !seen.contains m then logInfo m!"DEFINITIONS_ONLY|{m}"
"""
        auditor=out/"IndependentAudit.lean"
        auditor.write_text(program,encoding="utf-8")
        report=run([exe,"-DwarningAsError=true",auditor.name],out,env)
        records=sorted(re.findall(r"(?m)AUDIT\|([^|\r\n]+)\|([^|\r\n]+)\|([^\r\n]*)",report))
        actual=set()
        edges={}
        for m,n,deps in re.findall(r"(?m)EDGE\|([^|\r\n]+)\|([^|\r\n]+)\|([^\r\n]*)",report):
            edges[n]={"module":m,"uses":sorted(set(deps.split(","))-{""})}
        if not edges or any(n not in edges for m,n,axs in records):
            raise RuntimeError("Incomplete declaration-level graph.")
        if args.graph:
            args.graph.with_name("declaration-graph.json").write_text(
                json.dumps(dict(sorted(edges.items())),ensure_ascii=False,indent=1)+"\n",encoding="utf-8")
        if not records:
            raise RuntimeError("No kernel theorem records.")
        for m,n,axioms in records:
            ax=set(axioms.split(","))-{""}
            if ax-ALLOWED:
                raise RuntimeError(f"{m}.{n} depends on {ax-ALLOWED}")
            actual.update(ax)
            emit(f"AUDIT|{m}|{n}|{','.join(sorted(ax))}")
        emit(f"PASS {len(order)} modules; {len(records)} kernel theorem constants (including generated auxiliaries).")
        emit("Axiom union: "+", ".join(sorted(actual)))
        for axline in sorted(re.findall(r"(?m)AXIOM_DECL\|[^\r\n]*", report)):
            emit(axline)
            if "unsafe=true" not in axline:
                raise RuntimeError("Investigate project-owned axiom declaration: "+axline)
        emit("No additional transitive proof axioms. Compiler-generated implementation declarations are listed above for inspection.")
    print(f"Audit complete: {args.log}")

if __name__=="__main__":
    main()
