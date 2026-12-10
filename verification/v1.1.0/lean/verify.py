"""Rebuild the project and extract kernel types, declaration edges and axioms. Python 3.9+."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ENTRY = """ClusterTheoremOne.exponentialDistance ClusterPhysicalSites.finiteWitness EndpointFace.face_count EndpointWhitening.absolute ConeBudget.sharp_closed_cone PhysicalMetricTransport.exponential EndpointBoundary.raw_minimal_cosine EndpointWorstDesign.all_designs SingularRates.raw_joint KernelDistance.chart StieltjesDesign.time_max StieltjesAxis.added_point_max GaussianBudgetPhysical.exact Round7Interfaces.exact_lower_moment_recovery Round7Interfaces.companion_interval_iff Round7Contact.interval_from_tilted_quadrature Round7Contact.switch_branch_slope Round7SharpAnchor.exact_reserved_recovery Round7SharpAnchor.variation Round7SharpAnchor.crossing Round7SharpAnchor.exact_quadrature_reading KernelGlobal.barrier ClusterExactNodes.exactNodes ClusterJetCriterion.physical EndpointInverse.physical EndpointRealization.realize EndpointIdentification.unique_coefficients ClusterSchurOrthogonal.inverse_principal PhysicalMetricTransport.endpoint_maximum EndpointCone.finite_sharp EndpointWorstDesign.finite_strict SingularBudget.sharp_inflation SingularFixed.raw_fixed StieltjesPerturbSupport.uniform_threshold KernelNaturalLower.lower KernelTransfer.raw_reading_transfer RoundFiveAlignment.witness_in_plane CubicCriticalPhysical.active""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, cwd, env=None):
    p = subprocess.run(list(map(str,args)), cwd=cwd, env=env, capture_output=True,
                       encoding="utf8", errors="replace")
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout

def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf8")

def code_lines(content):
    # Retain line numbers while discarding line comments, nested block comments and strings.
    i, depth, out = 0, 0, []
    while i < len(content):
        c, tag = content[i], content[i:i+2]
        if tag == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and tag == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\\n" if c == "\\n" else " ")
            i += 1
        elif tag == "--":
            j = content.find("\\n",i)
            j = j if j >= 0 else len(content)
            out.append(" "*(j-i))
            i = j
        elif c == '"':
            j = i+1
            while j < len(content):
                if content[j] == "\\\\": j += 2
                elif content[j] == '"':
                    j += 1
                    break
                else: j += 1
            out.append("".join("\\n" if d=="\\n" else " " for d in content[i:j]))
            i = j
        else:
            out.append(c)
            i += 1
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out)

def main():
    p = argparse.ArgumentParser(__doc__)
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--mathlib", required=True, type=Path)
    p.add_argument("--packages", type=Path, help="Directory containing the pinned transitive checkouts; defaults to mathlib/.lake/packages")
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--repository", type=Path, help="Read project sources from an unpacked source repository.")
    p.add_argument("--objects-for-audit-only", type=Path, help="Audit previously built objects. Does not count as a fresh build.")
    a = p.parse_args()
    if a.jobs < 1:
        p.error("--jobs must be positive")
    lean, ml, ev = a.lean.resolve(), a.mathlib.resolve(), a.output.resolve()
    ev.mkdir(parents=True, exist_ok=True)
    repository = a.repository.resolve() if a.repository else None
    src = (repository or ROOT) / "lean"
    version = run([lean, "--version"], src).strip()
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(version)
    pins, libs = [], []
    for pkg in json.loads((src/"lake-manifest.json").read_text())["packages"]:
        d = ml if pkg["name"] == "mathlib" else (a.packages.resolve() if a.packages else ml/".lake/packages")/pkg["name"]
        head = run(["git","rev-parse","HEAD"],d).strip()
        clean = not run(["git","status","--porcelain","--untracked-files=no"],d).strip()
        if head != pkg["rev"] or not clean:
            raise ValueError((pkg["name"], head, clean))
        pins.append(dict(name=pkg["name"],rev=head,tracked_clean=clean))
        libs.append(d/".lake/build/lib/lean")
    write_json(ev/"dependencies.json",dict(toolchain=version,pins=pins))
    obj = a.objects_for_audit_only.resolve() if a.objects_for_audit_only else ev/"objects"
    if not a.objects_for_audit_only and obj.exists() and any(obj.iterdir()):
        raise ValueError("Use a new output/objects directory for a clean build.")
    obj.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[obj,*libs])))
    sources = list(src.glob("*.lean"))
    if repository:
        sources.extend([
            repository / "reviews/round4/endpoint-normalization/EndpointNormalization.lean",
            repository / "reviews/round5/verification/Round5Alignment.lean",
        ])
    modules = {path.stem: path for path in sorted(sources, key=lambda path: path.stem)}
    if len(modules) != len(sources):
        raise ValueError("Duplicate Lean module names")
    graph, decls, source_hash = {}, [], {}
    blocked = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|opaque|unsafe|native_decide|implemented_by|extern|ofReduceBool|ofReduceNat|trustCompiler)\b")
    for m,path in modules.items():
        code = code_lines(path.read_text(encoding="utf-8-sig"))
        if hit := blocked.search(code):
            raise ValueError((m,hit[0]))
        imports = re.findall(r"(?m)^\s*import\s+([\w.]+)",code)
        graph[m] = [i for i in imports if i in modules]
        source_hash[m] = sha(path)
        for hit in re.finditer(r"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*(?:(private|protected)\s+)?(theorem|lemma)\s+([^\s{:（(]+)",code):
            decls.append(dict(module=m,line=code[:hit.start()].count("\n")+1,
                             visibility=hit[1] or "default",kind=hit[2],name=hit[3]))
    write_json(ev/"named-source-statements.json",decls)
    write_json(ev/"module-graph.json",graph)
    write_json(ev/"source-sha256.json",source_hash)
    if not a.objects_for_audit_only:
        sorter = TopologicalSorter(graph)
        sorter.prepare()
        with (ev/"compilation.tsv").open("w",encoding="utf8") as log, ThreadPoolExecutor(a.jobs) as pool:
            print("module\tseconds\tsource_sha256",file=log,flush=True)
            def build(m):
                t=time.monotonic()
                path = modules[m]
                run([lean, "-DwarningAsError=true", "-o", obj / (m + ".olean"), path.name], path.parent, env)
                return m,round(time.monotonic()-t,2),source_hash[m]
            while sorter.is_active():
                ready=sorter.get_ready()
                for tup in pool.map(build,ready):
                    print(*tup,sep="\t",file=log,flush=True)
                sorter.done(*ready)
    if any(not (obj/(m+".olean")).is_file() for m in modules):
        raise ValueError("Missing project object")
    audit = (ROOT/"kernel-audit.lean.in").read_text(encoding="utf8")
    program = "\n".join("import "+m for m in modules)+"\n"+audit.replace("@@MODULES@@",", ".join(chr(96)+m for m in modules))
    auditor = obj/"Round7AuditProgram.lean"
    auditor.write_text(program,encoding="utf8")
    report=run([lean,"-DwarningAsError=true",auditor.name],obj,env)
    (ev/"kernel-audit.log").write_text(report,encoding="utf8")
    edges, owner, roots, all_axioms = {}, {}, [], []
    for line in report.splitlines():
        fields=line.split("|")
        if fields[0]=="EDGE":
            _,m,n,deps=fields
            edges[n]=sorted(set(filter(None,deps.split(","))))
            owner[n]=m
        elif fields[0]=="ROOT":
            roots.append(fields[2])
        elif fields[0]=="PROJECT_AXIOM":
            all_axioms.append(line)
    count=int(re.search(r"COUNT\|(\d+)",report)[1])
    axs=set(re.search(r"AXIOM_UNION\|\[([^\]]*)\]",report)[1].split(", "))
    if count!=len(set(roots)) or "SAFE_AXIOMS|[]" not in report or axs!=ALLOWED:
        raise ValueError("Kernel audit failed")
    write_json(ev/"declaration-graph.json",{n:dict(module=owner[n],uses=edges[n]) for n in sorted(edges)})
    closures={}
    for n in ENTRY:
        if n not in roots: raise ValueError(n)
        seen, stack=set(),[n]
        while stack:
            k=stack.pop()
            if k in seen: continue
            seen.add(k)
            stack.extend(edges[k])
        closures[n]=dict(declarations=sorted(seen),modules=sorted(set(owner[k] for k in seen)))
    write_json(ev/"entry-transitive-closure.json",closures)
    show = obj/"Round7Types.lean"
    show.write_text("\n".join("import "+m for m in modules)+"\nset_option format.width 115\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n"+
                    "\n".join("#check @"+n+"\n#print axioms "+n for n in ENTRY)+
                    "\n#print PhysicalCollision.exponentialDistance\n#print PhysicalCollision.uniformGap\n#print PhysicalCollision.finiteGap\n#print PhysicalCollision.alternatives\n#print PhysicalCollision.gamma\n#print KernelDistance.values\n#print SingularRates.rates\n#print StieltjesAxis.admissible\n",encoding="utf8")
    types=run([lean,"-DwarningAsError=true",show.name],obj,env)
    if "sorryAx" in types or "sorryAx" in axs: raise ValueError("proof hole")
    (ev/"kernel-entry-types-and-axioms.txt").write_text(types,encoding="utf8")
    write_json(ev/"summary.json",dict(modules=len(modules),source_named=len(decls),
        public_source_named=sum(d["visibility"]!="private" for d in decls),
        kernel_theorem_constants=count,axiom_union=sorted(axs),
        generated_implementation_declarations=all_axioms, safe_project_axioms=0,
        new_compilations=0 if a.objects_for_audit_only else len(modules),
        dependency_cache="Pinned upstream .olean libraries, not rebuilt from source."))
    print(json.dumps(json.loads((ev/"summary.json").read_text(encoding="utf8")), ensure_ascii=True))
if __name__=="__main__":
    main()


