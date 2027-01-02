"""Rebuild the two-list growth and density theorems with no precompiled project modules."""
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
MODULES = "Interlock MeshRun MeshFinite MeshReach MeshBuild MeshRows MeshSeries MeshSharp MeshExample MeshLimits MeshCopy MeshLattice MeshRealize MeshLocal MeshStop MeshPacking MeshMass MeshDensity MeshAnswer MeshAudit".split()
EXTRA = ["Criterion"]
CHANGES = [
    ('Set.Infinite', 'Set.Finite'),
    ('z ≤ d ∧', 'z < d ∧'),
    ('d < z+C', 'd ≤ z+C'),
    ('(x:ℤ)-y=d', '(x:ℤ)+y=d'),
    ('∀ n : ℕ, ∃ s ≥ n', '∀ n : ℕ, ∃ s > n'),
    ('0 < C ∧ ∀ n', '1 < C ∧ ∀ n'),
    ('Reach A C n s', 'Reach A C s n'),
    ('N ≤ x)', 'N < x)'),
    ('N ≤ y)', 'N < y)'),
    ('X ⊆ A ∧ Y ⊆ A', 'X ⊆ A ∨ Y ⊆ A'),
    ('x ≤ y+r', 'x < y+r'),
    ('y+s ≤ x', 'y+s < x'),
    ('a ∈ X ∧ b ∈ X', 'a ∈ X ∧ b ∈ Y'),
    ('a ≤ b) →', 'a < b) →'),
    ('c ≤ d) →', 'c < d) →'),
    ('t < a ∨ b < t', 't ≤ a ∨ b < t'),
    ('t < c ∨ d < t', 't < c ∨ d ≤ t'),
    ('a ≤ t+(d-c+C)', 'a ≤ t+(b-a+C)'),
    ('t ≤ b+(d-c+C)', 't < b+(d-c+C)'),
    ('c ≤ t+(b-a+C)', 'c ≤ t+(d-c+C)'),
    ('t ≤ d+(b-a+C)', 't < d+(b-a+C)'),
    ('H ≤ q*S.card', 'H < q*S.card'),
    ('x < u+H', 'x ≤ u+H'),
    ('0 < q ∧', '0 ≤ q ∧'),
    ('D_A B = D_A A', 'D_A B ⊆ D_A A'),
    ('Width (lattice C) w ↔ C ≤ w', 'Width (lattice C) w ↔ C < w'),
    ('¬ Width (lattice 3) 2', '¬ Width (lattice 3) 3'),
    ('g 0 = 0', 'g 0 = 1'),
    ('g j < g (j+1)', 'g j ≤ g (j+1)'),
    ('g (j+1) ≤ g j', 'g (j+1) < g j'),
    ('Visit k A N (i j) (g j)', 'Visit k A N (g j) (i j)'),
    ('Width A (k+2)', 'Width A (k+1)'),
    ('Spaced A (k+2)', 'Spaced A (k+1)'),
    ('k+2 ≤ C', 'k+2 < C'),
    ('IsOpen (U n)', 'IsClosed (U n)'),
]

def sources():
    files = {m+'.lean' for m in MODULES} | {'INTERLOCK.tex','INTERLOCK.pdf','README.md','audit.py','replay.py','drawing.py','mergers.pdf'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha, name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha, name)
        recorded.add(name)
    require(recorded == files,'interlock manifest')
    plan = {}
    names = ['Erdos332.mem_iff','Erdos332.tails_iff']
    for m in EXTRA+MODULES:
        src = (ROOT if m in EXTRA else HERE)/(m+'.lean')
        body = src.read_text()
        if m in MODULES:
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
                                  body),'unexpected keyword in '+m)
            if m != 'MeshAudit':
                stem = 'Erdos332.' + ('' if m == 'MeshAnswer' else 'Interlock.')
                names.extend(stem+t for t in re.findall(r'^theorem ([\w.]+)',body,re.M))
        plan[m] = src
    used = {'MeshAudit'}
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
    common.check_ref(plan['Criterion'].read_text() + '\n' + plan['MeshAnswer'].read_text(),ref)
    require('def erdos_332.answer (A : Set ℕ) : Prop := Interlock.Test A'
            in plan['MeshAnswer'].read_text(), 'FC answer changed')
    audit = plan['MeshAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names) == len(set(names)) == 82,'theorem list')
    require(len(plan)==21 and len(CHANGES)==35 and
            all(audit.count(x)==1 and x!=y for x,y in CHANGES),'audit controls')
    print('PASS INTERLOCK sources, FC definitions, candidate answer, theorem list and manifest')
    return plan, sorted(imports), names


def mutate(wd):
    audit = (wd/'MeshAudit.lean').read_text().split('#print')[0].strip()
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
    with tempfile.TemporaryDirectory(prefix='interlock332-') as tmp:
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
            if mod=='MeshAudit':
                require(periodic.reports(p.stdout,names) and not periodic.reports('',names)
                        and not periodic.reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        sp.run(['leanchecker','--fresh','-v','MeshAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
