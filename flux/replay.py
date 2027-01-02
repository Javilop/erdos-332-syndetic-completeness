#!/usr/bin/env python3
"""Replay the component test and its applications from pinned Lean sources."""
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
spec = importlib.util.spec_from_file_location('common', ROOT/'verify.py')
common = importlib.util.module_from_spec(spec)
spec.loader.exec_module(common)
require = common.require
CHANGES = [
    ["∃ N H b, Stage","∃ N H b, ¬ Stage"],
    ["Finset.Iic N","Finset.Iio N"],
    ["(2*(i+u))","(2*(i+u)+1)"],
    ["t+1 ∉ V","t+1 ∈ V"],
    ["s+i*L","s+i+L"],
    ["(s+(i+1)*L)","(s+(i+2)*L)"],
    ["min b (x i)","max b (x i)"],
    ["(y i)^2","(y i)^3"],
    ["k+m ≤ H","k+m < H"],
    ["(L+2*m)*b","(L+m)*b"],
    ["(H-m)*E","(H-m+1)*E"],
    ["2*k*m*T <","2*k*m*T ≤"],
    ["(k+m) (b k)","(k+m) (b (k+1))"],
    ["∀ᶠ k in atTop, ∀ s < L","∀ᶠ k in atTop, ∀ s ≤ L"],
    ["Finset.range u).filter","Finset.range (u+1)).filter"],
    ["j ∈ A ↔ j ∈ X","j ∈ A → j ∈ X"],
    ["n=q i ∧","n=q i+1 ∧"],
    ["|a*n-v| <","|a*n-v| ≤"],
    ["a*(n:ℝ)^2-w|","a*(n:ℝ)^3-w|"],
    ["q i ≤ n ∧","q i < n ∧"],
    ["n < q (i+1)","n ≤ q (i+1)"],
    ["|c*n-v| < r i","|c*n-v| < r (i+1)"],
    ["7/16 <","3/8 <"],
    ["< 9/16","< 5/8"],
    ["(q i)^3","(q i)^2"],
    ["Antitone r","Monotone r"],
    ["Finset.range u, (r i)^3","Finset.range u, (r i)^2"],
    ["1/500 ≤","1/500 <"],
    ["z.1 ≤ 1/499","z.1 < 1/499"],
    ["Width X 47","Width X 46"],
    ["D_A Y = D_A X","D_A Y ⊆ D_A X"],
    ["K < 16*m","K ≤ 16*m"],
    ["K < R →","K ≤ R →"],
    ["flips A X (q J)","flips A X (q J+1)"],
    ["Width A (m*47)","Width A (m*46)"],
    ["d < z+(w:ℤ)","d ≤ z+(w:ℤ)"],
    ["L ∣ q i","L ∣ q i+1"],
    ["⌊K/16⌋₊+1","⌊K/16⌋₊+2"],
    ["w < m*L","w ≤ m*L"],
    ["(16*F.card)","(15*F.card)"],
    ["((s:ℤ)+1) ∉ D_A A","((s:ℤ)+1) ∈ D_A A"],
    ["w j = true","w j = false"],
    ["24*v j","32*v j"],
    ["IsClosed (C i)","IsOpen (C i)"],
    ["((d:ℤ)+1) ∈","((d:ℤ)+2) ∈"],
    ["w ∉ C i","w ∈ C i"],
    ["Width (tape w) 94","Width (tape w) 93"],
    ["sup x + C - 1","sup x + C - 2"],
    ["min level (x j)","max level (x j)"],
    ["C*(H-m)*squares","C*(H-m+1)*squares"],
    ["2*k*m*total","k*m*total"],
    ["C*total^2","C*total^3"],
    ["(L+2*m) (n+m)","(L+m) (n+m)"],
    ["Score.Free A L m","Score.Free A L (m+1)"],
]


def mutants(audit):
    header = audit.split('example ',1)[0].strip()
    examples = audit.split('\nend\nend Erdos332')[0].split('\nexample ')[1:]
    require(len(examples)==20, 'example inventory')
    sections = [header]
    spans = []
    for a,b in CHANGES:
        hits = [e for e in examples if a in e]
        require(a!=b and len(hits)==1 and hits[0].count(a)==1,a)
        n = len('\n\n'.join(sections).splitlines())+2
        text = 'example '+hits[0].strip().replace(a,b)
        sections.append(text)
        spans.append((n,n+text.count('\n')))
    return '\n\n'.join(sections+['end\nend Erdos332'])+'\n',spans


def mutate(wd):
    src,spans = mutants((wd/'FluxAudit.lean').read_text())
    (wd/'Changed.lean').write_text(src)
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(spans) or proc.stdout.count('error:')!=len(spans):
        raise RuntimeError(proc.stdout[:2500])
    for n,((line,err),(l,u)) in enumerate(zip(diagnostics,spans),1):
        require(l<=int(line)<=u and err.startswith('Type mismatch'),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def sources():
    files = {'Flux.lean','Obstruction.lean','Score.lean','FluxAudit.lean','FLUX.tex','FLUX.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded==files,'flux files')
    plan = {'Criterion':ROOT/'Criterion.lean','Flux':HERE/'Flux.lean',
            'Obstruction':HERE/'Obstruction.lean',
            'Score':HERE/'Score.lean','FluxAudit':HERE/'FluxAudit.lean'}
    common.check_ref((ROOT/'Criterion.lean').read_text()+'\n'+(HERE/'Flux.lean').read_text(),
                     (ROOT/'reference/332.lean.txt').read_text())
    imports = set()
    allowed = {'Criterion':[], 'Flux':['Criterion'], 'Obstruction':['Flux'], 'Score':['Flux'],
               'FluxAudit':['Obstruction','Score']}
    for mod,path in plan.items():
        src = path.read_text()
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', src, flags=re.S))
        require(not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            code),'unexpected declaration in '+mod)
        deps = re.findall(r'^import ([\w.]+)$',code,re.M)
        require([i for i in deps if not i.startswith('Mathlib.')] == allowed[mod],mod)
        imports.update(i for i in deps if i.startswith('Mathlib.'))
    body = (HERE/'Flux.lean').read_text()+(HERE/'Obstruction.lean').read_text()+(HERE/'Score.lean').read_text()
    names = []
    ns = ''
    for line in body.splitlines():
        if line.startswith('namespace '):
            ns = line.split()[1]
        if line.startswith('theorem '):
            names.append(ns+'.'+line.split()[1])
    audit = (HERE/'FluxAudit.lean').read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names)==len(set(names))==253,'public theorem list')
    require(len(mutants(audit)[1])==54,'mutation inventory')
    print('PASS source manifests, full FC signature, five modules and 253 public theorem names')
    return plan,sorted(imports),names


def reports(text,names):
    lines = text.strip().splitlines()
    if len(lines)!=len(names):
        return False
    for name,line in zip(names,lines):
        if line==f"'{name}' does not depend on any axioms":
            continue
        lead = f"'{name}' depends on axioms: ["
        if not (line.startswith(lead) and line.endswith(']') and
                set(line[len(lead):-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
            return False
    return True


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
            common.run(ROOT,'lean','--version'),'Lean revision')
    os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='flux332-') as tmp:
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
            if mod=='FluxAudit':
                require(reports(p.stdout,names) and not reports('',names)
                        and not reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        # A fresh replay of the top module includes its entire import closure.
        sp.run(['leanchecker','--fresh','-v','FluxAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay of FluxAudit and all imports')


if __name__ == '__main__':
    main()
