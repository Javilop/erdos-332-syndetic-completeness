#!/usr/bin/env python3
"""Replay the Hamming profile test and the two exact thresholds from pinned Lean sources."""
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
 [0,"HasBoundedGaps (D_A A)","¬ HasBoundedGaps (D_A A)"],
 [1,"∃ L m : ℕ","∀ L m : ℕ"],
 [1,"0 < L","1 < L"],
 [1,"∀ t : ℕ","∃ t : ℕ"],
 [1,"(p-m)*","(p+m)*"],
 [1,"w j c = w i c","w j c ≠ w i c"],
 [1,"< p*n^2","≤ p*n^2"],
 [1,"< p*n^2","< p*n"],
 [2,"p^5*L ≤","p^4*L ≤"],
 [2,"a ∈ A","a ∉ A"],
 [2,"b ∈ A","b ∉ A"],
 [2,"a < b","a ≤ b"],
 [2,"b < (p+1)","b ≤ (p+1)"],
 [2,"b ≤ a+p*L","b < a+p*L"],
 [2,"b ≤ z","b < z"],
 [3,"w i c < p","w i c ≤ p"],
 [3,"w i c * L <","w i c * L ≤"],
 [3,"y i c ≤ x i c","y i c < x i c"],
 [3,"i*p+c < j*p+b","i*p+c ≤ j*p+b"],
 [3,"x i c < x j b","x i c ≤ x j b"],
 [3,"b = y i c","b = x i c"],
 [4,"z ≤ d","z < d"],
 [4,"d < z+","d ≤ z+"],
 [4,"(m+1)*L-1","(m+1)*L-2"],
 [5,"p*n^2","p*n^3"],
 [5,"w < p*","w ≤ p*"],
 [6,"m ≤ w i c","m < w i c"],
 [6,"m*n ≤","m*n <"],
 [6,"= 1) ∧","≤ 1) ∧"],
 [6,"w i c < p","w i c ≤ p"],
 [6,"(p-m)*(p-1)","(p-m)*p"],
 [7,"(p-1)^2","(p-1)^3"],
 [7,"h ≠ 0","h = 0"],
 [7,"p = 2^h + 1","p = 2^h"],
 [8,"(p-1)^2","(p-1)^3"],
 [8,"≤ C*N p","< C*N p"],
 [8,"∃ C : ℕ","∀ C : ℕ"],
 [8,"∀ t : ℕ","∃ t : ℕ"],
 [9,"if w j c = w i c","if w j c ≠ w i c"],
 [9,"= 1 :=","= 2 :="],
 [9,"i ≠ j","i = j"],
 [10,"(∃ A, Realizes","(∀ A, Realizes"],
 [10,"Rate N ↔ ∀","Rate N ↔ ∃"],
 [10,"HasBoundedGaps (D_A A)","¬ HasBoundedGaps (D_A A)"],
 [10,"d = (0:ℤ)","d = (1:ℤ)"],
 [11,"∃ A, Realizes","∀ A, Realizes"],
 [11,"< m*N p","≤ m*N p"],
 [11,"(m+1)*L-1","(m+1)*L-2"],
 [11,"(m+2)*L-1","(m+2)*L"],
 [11,"∀ B, Realizes","∃ B, Realizes"],
 [12,"(p-1)/2","(p-1)/3"],
 [13,"/2 + 1","/2 + 2"],
 [14,"∀ w < 4*L-1","∀ w ≤ 4*L-1"],
 [14,"∀ w < 3*L-1","∀ w ≤ 3*L-1"],
 [14,"→ Wide A (3*L-1)","→ Wide A (3*L-2)"],
 [14,"Realizes B L above","Realizes B L Profiles.boundary"],
 [15,"D_A A = {0}","D_A A = {1}"],
 [15,"D_A B = Set.univ","D_A B = ∅"],
 [16,"¬ erdos_332.answer","erdos_332.answer"],
]


def mutants(audit):
    header = audit.split('example ',1)[0].strip()
    examples = audit.split('\nend\nend Erdos332')[0].split('\nexample ')[1:]
    require(len(examples)==17, 'example inventory')
    sections = [header]
    spans = []
    for j,a,b in CHANGES:
        hits = [examples[j]]
        require(a!=b and len(hits)==1 and hits[0].count(a)==1,a)
        n = len('\n\n'.join(sections).splitlines())+2
        text = 'example '+hits[0].strip().replace(a,b)
        sections.append(text)
        spans.append((n,n+text.count('\n')))
    return '\n\n'.join(sections+['end\nend Erdos332'])+'\n',spans


def mutate(wd):
    src,spans = mutants((wd/'ProfilesAudit.lean').read_text())
    (wd/'Changed.lean').write_text(src)
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(spans) or proc.stdout.count('error:')!=len(spans):
        raise RuntimeError(proc.stdout[:2500])
    for n,((line,err),(l,u)) in enumerate(zip(diagnostics,spans),1):
        require(l<=int(line)<=u and err.startswith('Type mismatch'),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def sources():
    files = {'Profiles.lean','ProfilesAudit.lean','PROFILES.tex','PROFILES.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded==files,'profiles files')
    plan = {'Criterion':ROOT/'Criterion.lean','Profiles':HERE/'Profiles.lean',
            'ProfilesAudit':HERE/'ProfilesAudit.lean'}
    require(common.digest(plan['Criterion'].read_bytes()) ==
            '8ae9709191f47e4b858d14d8b857ef6e0d27ab914d2838f1bcfd4bb4673be01a','Criterion')
    common.check_ref(plan['Criterion'].read_text()+'\n'+plan['Profiles'].read_text(),
                     (ROOT/'reference/332.lean.txt').read_text())
    imports = set()
    allowed = {'Criterion':[], 'Profiles':['Criterion'], 'ProfilesAudit':['Profiles']}
    for mod,path in plan.items():
        src = path.read_text()
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', src, flags=re.S))
        require(not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            code),'unexpected declaration in '+mod)
        deps = re.findall(r'^import ([\w.]+)$',code,re.M)
        require([i for i in deps if not i.startswith('Mathlib.')] == allowed[mod],mod)
        imports.update(i for i in deps if i.startswith('Mathlib.'))
    body = (HERE/'Profiles.lean').read_text()
    names = []
    ns = []
    for line in body.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end '):
            require(ns and ns.pop()==line.split()[1],line)
        if line.startswith('theorem '):
            names.append('.'.join([*ns,line.split()[1]]))
    require(not ns, 'closed namespaces')
    audit = (HERE/'ProfilesAudit.lean').read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names)==len(set(names))==70,'public theorem list')
    require(len(mutants(audit)[1])==59,'mutation inventory')
    print('PASS source manifests, full FC signature, three modules and 70 public theorem names')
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
    with tempfile.TemporaryDirectory(prefix='profiles332-') as tmp:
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
            if mod=='ProfilesAudit':
                require(reports(p.stdout,names) and not reports('',names)
                        and not reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        # A fresh replay of the top module includes its entire import closure.
        sp.run(['leanchecker','--fresh','-v','ProfilesAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay of ProfilesAudit and all imports')


if __name__ == '__main__':
    main()
