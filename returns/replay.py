"""Verify the rotated samples against the unchanged two-list rule and FC definitions."""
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
spec = importlib.util.spec_from_file_location('mesh', ROOT / 'interlock' / 'replay.py')
mesh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mesh)
common = mesh.common
require = common.require
MODULES = "ReturnStep ReturnModel ReturnParabola ReturnTransfer ReturnThin ReturnChannel ReturnFence ReturnCuts ReturnBudget ReturnSupport ReturnOrbit ReturnDelay ReturnJoint ReturnGeneric ReturnCycle ReturnUpper ReturnLower ReturnWindows ReturnSpectrum ReturnDirect ReturnShear ReturnGrid ReturnVisits ReturnAnswer ReturnAudit".split()
CHANGES = [
    ('StrictMono q ∧', 'StrictAnti q ∧'),
    ('q j + d < q (j+1)', 'q j + d ≤ q (j+1)'),
    ('∀ j, 0 < u j', '∀ j, 0 ≤ u j'),
    ('Antitone u', 'Monotone u'),
    ('Tendsto u atTop (𝓝 0)', 'Tendsto u atTop (𝓝 1)'),
    ('|y - k - z| < w', '|y - k - z| ≤ w'),
    ('a*q j', 'b*q j'),
    ('a*(q j:ℝ)^2', 'a*(q j:ℝ)^3'),
    ('n=q j ∨ n=q j+h', 'n=q j ∧ n=q j+h'),
    ('q 0 ≤ n', 'q 0 < n'),
    ('q j ≤ n →', 'q j < n →'),
    ('Near (b*n)', 'Near (a*n)'),
    ('(1/2) (1/16)', '(1/2) (u 0)'),
    ('(t:ℤ)-q j=d', '(t:ℤ)+q j=d'),
    ('¬Near (b*t) 0 (u j)', '¬Near (b*t) 0 (u (j+1))'),
    ('Near (b*q j) z', 'Near (b*q j) (-z)'),
    ('1/500 ≤ a', '1/501 ≤ a'),
    ('→ 24 ≤ h →', '→ 23 ≤ h →'),
    ('Dense (Typical q u)', 'IsClosed (Typical q u)'),
    ('p.1 ≤ 1/499', 'p.1 ≤ 1/498'),
    ('p.1 p.2 h) 47', 'p.1 p.2 h) 46'),
    ('↔ 24 ≤ h) ∧', '↔ 23 ≤ h) ∧'),
    ('↔ 24 ≤ h ∧ h ≤ C', '↔ 24 ≤ h ∧ h < C'),
    ('↔ 47 ≤ w', '↔ 46 ≤ w'),
    ('a b h)) := @Rare.obstruct', 'a b (h+1))) := @Rare.obstruct'),
    ('d-h ∈ Arc a', 'd+h ∈ Arc a'),
    ('(a*(n:ℝ)^2-p) 992605', '(a*(n:ℝ)^2-p) 992606'),
    ('d < z+47', 'd < z+46'),
    ('p+r < t', 'p+r ≤ t'),
    ('t+r < p+h', 't+r ≤ p+h'),
]


def sources():
    files = {m+'.lean' for m in MODULES} | {'RETURNS.tex', 'RETURNS.pdf', 'README.md',
        'audit.py', 'replay.py', 'circles.py', 'cycles.json', 'mk_cycles.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded == files,'return files')
    plan,mathlibs,old_names = mesh.sources()
    imports = set(mathlibs)
    names = []
    used = {'ReturnAudit'}
    for m in MODULES:
        path = HERE/(m+'.lean')
        body = path.read_text()
        require(m not in plan and not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            body),'unexpected declaration in '+m)
        if m != 'ReturnAudit':
            ns = re.findall(r'^namespace ([\w.]+)$',body,re.M)
            require(ns in [['Erdos332.Returns'],['Erdos332.Returns.Shear']],m)
            names.extend(ns[0]+'.'+t for t in re.findall(r'^theorem ([\w.]+)',body,re.M))
        for name in re.findall(r'^import ([\w.]+)$',body,re.M):
            if name.startswith('Mathlib.'):
                imports.add(name)
            else:
                require(name in plan,'import '+name)
                used.add(name)
        plan[m] = path
    require(set(MODULES) <= used and {'MeshAnswer','MeshLimits'} <= used, 'unused module')
    audit = plan['ReturnAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names) == len(set(names)) == 102,'theorem list')
    require(len(plan)==46 and len(CHANGES)==30 and
            all(audit.count(x)==1 and x!=y for x,y in CHANGES),'audit controls')
    print('PASS 25 new modules, FC bridge, statement inventory and manifest')
    return plan,sorted(imports),{'MeshAudit':old_names,'ReturnAudit':names}


def mutate(wd):
    audit = (wd/'ReturnAudit.lean').read_text().split('#print')[0].strip()
    imports,body = audit.split('/-!',1)
    body = '/-!'+body
    variants = [body.replace(a,b) for a,b in CHANGES]
    span = body.count('\n')+2
    require(all(v!=body and v.count('\n')+2==span for v in variants),'mutated audit')
    (wd/'Changed.lean').write_text(imports+'\n\n'.join(variants)+'\n')
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(variants) or proc.stdout.count('error:')!=len(variants):
        raise RuntimeError(proc.stdout[:2500])
    for n,(line,err) in enumerate(diagnostics,1):
        block = (int(line)-1-imports.count('\n'))//span+1
        require(n==block and err.startswith('Type mismatch'),(n,line,err))
        print('PASS new negative control',n,'rejected by type mismatch')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-cache',type=Path)
    parser.add_argument('--checks-only',action='store_true')
    parser.add_argument('--lean-only',action='store_true')
    args=parser.parse_args()
    require(__debug__ and not (args.checks_only and args.lean_only),'use one test mode and enable assertions')
    common.sources(not args.local_cache and not args.checks_only, core=True)
    plan,modules,reports = sources()
    if not args.lean_only:
        sp.run([sys.executable,'-IBS',str(HERE/'audit.py')],check=True)
    if args.checks_only:
        return
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in
            common.run(ROOT, 'lean', '--version'), 'Lean revision')
    os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='returns332-') as tmp:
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
            if mod in reports:
                names=reports[mod]
                check = mesh.periodic.reports
                require(check(p.stdout,names) and not check('',names)
                        and not check(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',sum(map(len,reports.values())),'axiom reports')
        mesh.mutate(wd)
        mutate(wd)
        for mod in ('ReturnAnswer','ReturnAudit'):
            sp.run(['leanchecker','--fresh','-v',mod],cwd=wd,check=True)
            print('PASS fresh kernel replay',mod)


if __name__ == '__main__':
    main()
