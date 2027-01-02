#!/usr/bin/env python3
"""Replay the exact signed difference dichotomy for two shifted samplings of a power from pinned Lean sources."""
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
 [1,"∃ c α β","∀ c α β"],
 [1,"1 < c","1 ≤ c"],
 [1,"c < 2","c ≤ 2"],
 [1,"0 < α","0 ≤ α"],
 [1,"Irrational α","¬ Irrational α"],
 [1,"∃ U","∀ U"],
 [1,"∀ t","∃ t"],
 [1,"U ≤ t","U < t"],
 [1,"t = i","t = 2*i"],
 [1,"t = β + j*α","t = β + j"],
 [1,"⌈t^c⌉₊ ∈ A","⌊t^c⌋₊ ∈ A"],
 [2,"∃ i j","∀ i j"],
 [2,"N ≤ (i:ℝ)","N < (i:ℝ)"],
 [2,"N ≤ β","N < β"],
 [2,"(i:ℝ)^c","(i:ℝ)^(c+1)"],
 [2,"(β+j*α)^c","(β+j*α)^(c+1)"],
 [2,"= d :=","= -d :="],
 [2,"Irrational α","¬ Irrational α"],
 [3,"a ∈ A","a ∉ A"],
 [3,"b ∈ A","b ∉ A"],
 [3,"(a:ℤ) - b","(a:ℤ) + b"],
 [3,"Set.Infinite","Set.Finite"],
 [3,"Set.univ :=","{0} :="],
 [4,"t = i","t = i+1"],
 [4,"t = β+j*α","t = β+j*α+1"],
 [4,"1 ≤ t","1 < t"],
 [4,"⌈t^c⌉₊","⌊t^c⌋₊"],
 [4,"if Irrational α","if ¬ Irrational α"],
 [4,"else {0}","else {1}"],
 [5,"β+j*(r:ℝ)","β+j*(r:ℝ)+1"],
 [5,"{0} :=","{1} :="],
 [6,"Set.univ :=","{0} :="],
 [7,"x+k*h","x+(k+1)*h"],
 [7,"z^(c-k)","z^(c+k)"],
 [8,"|x-y-d|","|x+y-d|"],
]

def mutants(audit):
    header = audit.split('example ',1)[0].strip()
    examples = audit.split('\nend\nend Erdos332')[0].split('\nexample ')[1:]
    require(len(examples)==9, 'example inventory')
    sections = [header+'\nset_option maxHeartbeats 2400000']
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
    src,spans = mutants((wd/'ExactAudit.lean').read_text())
    (wd/'Changed.lean').write_text(src)
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if 'timeout' in proc.stdout or 'Error pretty printing' in proc.stdout or proc.returncode != 1 or len(diagnostics)!=len(spans) or proc.stdout.count('error:')!=len(spans):
        raise RuntimeError(proc.stdout[:2500])
    for n,((line,err),(l,u)) in enumerate(zip(diagnostics,spans),1):
        require(l<=int(line)<=u and err.startswith(('Type mismatch','Application type mismatch')),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def sources():
    files = {'Exact.lean','ExactAudit.lean','EXACT.tex','EXACT.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded==files,'exact files')
    plan = {'Criterion':ROOT/'Criterion.lean','Curves':ROOT/'curves/Curves.lean','Exact':HERE/'Exact.lean',
            'ExactAudit':HERE/'ExactAudit.lean'}
    require(common.digest(plan['Criterion'].read_bytes()) ==
            '8ae9709191f47e4b858d14d8b857ef6e0d27ab914d2838f1bcfd4bb4673be01a','Criterion')
    require(common.digest(plan['Curves'].read_bytes()) == '291ed88b27915cf9bd6591b14584554ab10a4a92a5f17f5f18a209fb3c649634','Curves')
    common.check_ref(plan['Criterion'].read_text()+'\n'+plan['Exact'].read_text(),
                     (ROOT/'reference/332.lean.txt').read_text())
    imports = set()
    allowed = {'Criterion':[], 'Curves':['Criterion'], 'Exact':['Curves'], 'ExactAudit':['Exact']}
    for mod,path in plan.items():
        src = path.read_text()
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', src, flags=re.S))
        require(not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            code),'unexpected declaration in '+mod)
        deps = re.findall(r'^import ([\w.]+)$',code,re.M)
        require([i for i in deps if not i.startswith('Mathlib.')] == allowed[mod],mod)
        imports.update(i for i in deps if i.startswith('Mathlib.'))
    body = (HERE/'Exact.lean').read_text()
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
    audit = (HERE/'ExactAudit.lean').read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names)==len(set(names))==28,'public theorem list')
    require(len(mutants(audit)[1])==36,'mutation inventory')
    print('PASS source manifests, full FC signature, four modules and 28 public theorem names')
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
    with tempfile.TemporaryDirectory(prefix='exact332-') as tmp:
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
            if mod=='ExactAudit':
                require(reports(p.stdout,names) and not reports('',names)
                        and not reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        # A fresh replay of the top module includes its entire import closure.
        sp.run(['leanchecker','--fresh','-v','ExactAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay of ExactAudit and all imports')


if __name__ == '__main__':
    main()
