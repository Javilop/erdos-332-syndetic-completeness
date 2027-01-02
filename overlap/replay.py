"""Rebuild the overlap and coverage theorems with no precompiled project modules."""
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
MODULES = "OvFinite OvBound OvGap OvCost OvSample OvIslands OvOdd OvPack OvMean OvSharp OvStack OvTrace OvThreshold OvEndpoints OvOpen OvGrid OvReach OvEnvelope OvSplice OvDiagonal OvAnswer OvWide1 OvWide2 OvWide3 OvWide4 OvWide5 OvWide6 OvAudit".split()
EXTRA = "Criterion Pairs Reduction Borel".split()
CHANGES = [
  [
    "Set.Infinite",
    "Set.Finite"
  ],
  [
    "z ≤ d ∧",
    "z < d ∧"
  ],
  [
    "d < z+M",
    "d ≤ z+M"
  ],
  [
    "s+k ≤ H",
    "s+k < H"
  ],
  [
    "0 < k → s+k",
    "1 < k → s+k"
  ],
  [
    "(k:ℝ)^2",
    "(k:ℝ)^3"
  ],
  [
    "H ≤ a",
    "H < a"
  ],
  [
    "0 < r ∧ 0 < t",
    "0 ≤ r ∧ 0 < t"
  ],
  [
    "i j : ℕ, i ≤ j → j < H",
    "i j : ℕ, i < j → j < H"
  ],
  [
    "if i=j then t",
    "if i=j then 0"
  ],
  [
    "x+(j-i) ∈ F",
    "x+(j-i+1) ∈ F"
  ],
  [
    "i d * u i d) ≤ H*b",
    "i d * u i d) < H*b"
  ],
  [
    "≤ H*(2:ℝ)",
    "≤ H*(3:ℝ)"
  ],
  [
    "s n + j n",
    "s n + j n + 1"
  ],
  [
    "∃ n ≥ N, j n",
    "∃ n > N, j n"
  ],
  [
    "Overlap.test A 1 ↔",
    "Overlap.test A 2 ↔"
  ],
  [
    "d%2=0",
    "d%3=0"
  ],
  [
    "d%2=1",
    "d%3=1"
  ],
  [
    "(2*(k:ℤ))",
    "(3*(k:ℤ))"
  ],
  [
    "p i < p j",
    "p i ≤ p j"
  ],
  [
    "n*(2-b) ≤ 1",
    "n*(2-b) ≤ 2"
  ],
  [
    "n, IsOpen (U n)) ∧\n      {x",
    "n, IsClosed (U n)) ∧\n      {x"
  ],
  [
    "F ⊆ P ∧",
    "P ⊆ F ∧"
  ],
  [
    "∀ i ≥ n, x i = y i",
    "∀ i < n, x i = y i"
  ],
  [
    "d.natAbs ≤ n",
    "d.natAbs < n"
  ],
  [
    "HasBoundedGaps S :=",
    "HasBoundedGaps (Sᶜ) :="
  ],
  ["n < H ∧\n      ∃ (F", "n ≤ H ∧\n      ∃ (F"],
  ["F.card ≤ 6*H^2","F.card ≤ 6*H"],
  ["then r*H else", "then r else"],
  ["≤ H*2) →", "≤ H*3) →"],
  ["p n + l n ∈ A","p n + l n + 1 ∈ A"],
  ["∀ R : ℕ, ∃ B : ℕ","∃ R : ℕ, ∀ B : ℕ"],
  ["a ≤ b+R","a ≤ b+R+1"],
  ["a = x ∨ a = y","a = x ∧ a = y"],
  ["erdos_332.answer A ∧ grid A","Overlap.test A 1 ∧ grid A"],
  ["grid A ∧ HasBoundedGaps","grid A ∨ HasBoundedGaps"],
  ["z+(w:ℤ) ≤ d","z+(w:ℤ) < d"],
  ["∀ d ∈ D_A A, z ≤ d","∀ d ∈ D_A A, z < d"]
]


def sources():
    files = {m+'.lean' for m in MODULES} | {'OVERLAP.tex','OVERLAP.pdf','WIDE.md','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha, name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha, name)
        recorded.add(name)
    require(recorded == files,'overlap manifest')
    plan = {}
    names = ['Erdos332.mem_iff','Erdos332.tails_iff','Erdos332.has_prefix']
    for m in EXTRA+MODULES:
        src = (ROOT if m in EXTRA else HERE)/(m+'.lean')
        body = src.read_text()
        if m in MODULES:
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
                                  body),'unexpected keyword in '+m)
            if m != 'OvAudit':
                area = 'Reach.' if m in ('OvReach','OvEnvelope','OvSplice','OvDiagonal') else 'Overlap.'
                if m.startswith('OvWide'):
                    area = 'Overlap.Cycle.'
                stem = 'Erdos332.' + ('' if m == 'OvAnswer' else area)
                names.extend(stem+t for t in re.findall(r'^theorem ([\w.]+)',body,re.M))
        plan[m] = src
    used = {'OvAudit'}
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
    common.check_ref(plan['Criterion'].read_text() + '\n' + plan['OvAnswer'].read_text(),ref)
    require('def erdos_332.answer (A : Set ℕ) : Prop := Overlap.test A 2'
            in plan['OvAnswer'].read_text(), 'FC answer changed')
    audit = plan['OvAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names) == len(set(names)) == 126,'theorem list')
    require(len(plan)==32 and len(CHANGES)==38 and
            all(audit.count(x)==1 and x!=y for x,y in CHANGES),'audit controls')
    print('PASS OVERLAP sources, FC definitions, candidate answer, theorem list and manifest')
    return plan, sorted(imports), names


def mutate(wd):
    audit = (wd/'OvAudit.lean').read_text().split('#print')[0].strip()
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
        prefix = 'Type mismatch'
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
    with tempfile.TemporaryDirectory(prefix='overlap332-') as tmp:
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
            if mod=='OvAudit':
                require(periodic.reports(p.stdout,names) and not periodic.reports('',names)
                        and not periodic.reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        sp.run(['leanchecker','--fresh','-v','OvAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
