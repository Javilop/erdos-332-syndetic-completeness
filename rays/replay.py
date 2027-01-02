"""Rebuild the quadratic-column criterion with no precompiled project modules."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
spec = importlib.util.spec_from_file_location('periodic', ROOT / 'orbit' / 'replay.py')
periodic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(periodic)
common = periodic.common
require = common.require
MODULES = "RayStep RayCheck RayOpen RayExact RayScale RayIslands RaySquares RayShort RayBurst RaySites RayStrict RayMenu RayAnswer RayRows RayAudit".split()
EXTRA = "Pairs Reduction Borel Diagonal".split()
CHANGES = [
  [
    "Set.Infinite",
    "Set.Finite"
  ],
  [
    "z ≤ d",
    "z < d"
  ],
  [
    "d < z+2",
    "d < z+1"
  ],
  [
    "0 < h → ∃",
    "1 < h → ∃"
  ],
  [
    "1 ≤ (v-u)",
    "0 ≤ (v-u)"
  ],
  [
    "^2 ≤ 4",
    "^2 ≤ 5"
  ],
  [
    "32*h*",
    "16*h*"
  ],
  [
    "F.card+1",
    "F.card+2"
  ],
  [
    "i ∉ E",
    "i ∈ E"
  ],
  [
    "t ∉ F",
    "t ∈ F"
  ],
  [
    "i ≤ h*m",
    "i < h*m"
  ],
  [
    "B r t + t",
    "B r t + t + 1"
  ],
  [
    "(i:ℝ)^2",
    "(i:ℝ)^3"
  ],
  [
    "¬ (∃ U",
    "(∃ U"
  ],
  [
    "D_A A = univ",
    "D_A A = ∅"
  ],
  [
    " h 2 N :=",
    " h 1 N :="
  ],
  [
    "s i + i + 1 ≤ s (i+1)) → 0 ≤ α →\n    ((",
    "s i + i + 2 ≤ s (i+1)) → 0 ≤ α →\n    (("
  ],
  [
    "H*k ≤ n",
    "H*k < n"
  ],
  [
    "s (n+k) + 1",
    "s (n+k) + 2"
  ],
  [
    "0 < |α*q-p|",
    "0 ≤ |α*q-p|"
  ],
  [
    "*|α*q-p| < ε",
    "*|α*q-p| ≤ ε"
  ],
  [
    "    D_A {z | ∃ n : ℕ, 1 ≤ n",
    "    D_A {z | ∃ n : ℕ, 2 ≤ n"
  ],
  [
    "α*(n:ℝ))^2",
    "α*(n:ℝ))^3"
  ],
  [
    "squares α) := ray_answer_squares",
    "squares (α+1)) := ray_answer_squares"
  ]
]

def sources():
    files = {m+'.lean' for m in MODULES} | {'RAYS.tex','RAYS.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha, name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha, name)
        recorded.add(name)
    require(recorded == files,'rays manifest')
    existing, _, _ = periodic.sources()
    # Do not import OrbAnswer, which instantiates a different FC answer.
    plan = dict(list(existing.items())[:17])
    require(list(plan)[-1] == 'OrbScale', 'periodic plan')
    names = ['Erdos332.mem_iff','Erdos332.tails_iff','Erdos332.not_pi_locus','Erdos332.Orbit.sharp']
    for m in EXTRA+MODULES:
        src = (ROOT if m in EXTRA else HERE)/(m+'.lean')
        body = src.read_text()
        if m in MODULES:
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
                                  body),'unexpected keyword in '+m)
            if m != 'RayAudit':
                stem = 'Erdos332.' + ('' if m == 'RayAnswer' else 'Rays.')
                names.extend(stem+t for t in re.findall(r'^theorem ([\w.]+)',body,re.M))
        plan[m] = src
    used = {'RayAudit'}
    imports = set()
    for m,path in reversed(list(plan.items())):
        require(m in used,'unused module '+m)
        for name in re.findall(r'^import ([\w.]+)$',path.read_text(),re.M):
            if name.startswith('Mathlib.'):
                imports.add(name)
            else:
                require(name in plan and list(plan).index(name)<list(plan).index(m),name)
                used.add(name)
    ref = (ROOT/'reference/332.lean.txt').read_text()
    common.check_ref(plan['Criterion'].read_text() + '\n' + plan['RayAnswer'].read_text(),ref)
    require('def erdos_332.answer (A : Set ℕ) : Prop :=\n  passes A (menu geometric)'
            in plan['RayAnswer'].read_text(), 'FC answer changed')
    audit = plan['RayAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names) == len(set(names)) == 57,'theorem list')
    require(len(plan)==36 and len(CHANGES)==24 and
            all(audit.count(x)==1 and x!=y for x,y in CHANGES),'audit controls')
    print('PASS RAYS sources, FC definitions, candidate answer, theorem list and manifest')
    return plan, sorted(imports), names


def mutate(wd):
    audit = (wd/'RayAudit.lean').read_text().split('#print')[0].strip()
    imports, body = audit.split('/-!',1)
    body = '/-!'+body
    variants = [body.replace(a,b) for a,b in CHANGES]
    span = body.count('\n')+2
    require(all(v!=body and v.count('\n')+2==span for v in variants),'mutated audit')
    (wd/'Mutated.lean').write_text(imports+'\n\n'.join(variants)+'\n')
    proc = sp.run([*common.FLAGS,'Mutated.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Mutated.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(variants) or proc.stdout.count('error:')!=len(variants):
        raise RuntimeError(proc.stdout[:2500])
    for n,(line,err) in enumerate(diagnostics,1):
        block = (int(line)-1-imports.count('\n'))//span+1
        prefix = 'Application type mismatch' if n in (17,24) else 'Type mismatch'
        require(n==block and err.startswith(prefix),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-cache',type=Path)
    parser.add_argument('--checks-only',action='store_true')
    parser.add_argument('--lean-only',action='store_true')
    args=parser.parse_args()
    require(__debug__ and not (args.checks_only and args.lean_only),'use one test mode and enable assertions')
    common.sources(not args.local_cache and not args.checks_only, core=True)
    plan,modules,names = sources()
    if not args.lean_only:
        sp.run([sys.executable,'-IBS',str(HERE/'audit.py')],check=True)
    if args.checks_only:
        return
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in
            common.run(ROOT, 'lean', '--version'), 'Lean revision')
    os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='rays332-') as tmp:
        base=Path(tmp)
        libs=common.libraries(base,modules,args.local_cache)
        wd=base/'fresh'
        wd.mkdir()
        os.environ['LEAN_PATH']=os.pathsep.join(map(str,[wd,*libs]))
        for mod,src in plan.items():
            shutil.copyfile(src,wd/src.name)
            p=sp.run([*common.FLAGS,'-o',mod+'.olean',src.name],cwd=wd,
                     text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
            if p.returncode:
                raise RuntimeError(p.stdout[:5000])
            print('PASS',mod)
            if mod=='RayAudit':
                require(periodic.reports(p.stdout,names) and not periodic.reports('',names)
                        and not periodic.reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        sp.run(['leanchecker','--fresh','-v','RayAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
