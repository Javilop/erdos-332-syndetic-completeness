#!/usr/bin/env python3
"""Replay the clock experiment and its sharp width theorem from pinned Lean sources."""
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
 [0, "HasBoundedGaps (D_A A)", "¬ HasBoundedGaps (D_A A)"],
 [1, "v-w=h", "v+w=h"],
 [1, "B.card^2\n       ≤", "B.card^2\n       <"],
 [1, "f x-f z=h", "f x+f z=h"],
 [1, "p*B.card :=", "(p+1)*B.card :="],
 [2, "p-1", "p+1"],
 [2, "f a.1 - a.2", "f a.1 + a.2"],
 [3, "x a < y a", "x a ≤ y a"],
 [3, "2*(p*L)", "p*L"],
 [3, "c+a.2.val*L", "c+a.2.val+L"],
 [3, "y a ≤ x a+p*L", "y a < x a+p*L"],
 [3, "Set.InjOn x", "Set.InjOn y"],
 [3, "(S.image x ∪ S.image y)", "(S.image x ∩ S.image y)"],
 [3, ".card ≤ B.card", ".card ≤ B.card+1"],
 [3, "q*p)*L+L", "q*p)*L+L+1"],
 [4, "m+4", "m+3"],
 [4, "2*(k+m)+2", "2*(k+m)+1"],
 [4, "2*m*(k+m)", "m*(k+m)"],
 [4, "(m+1)*B.card", "(m+2)*B.card"],
 [4, "Scan.regular f B", "True"],
 [4, "A (2*L-1) m", "A (2*L-2) m"],
 [5, "16*k+40", "16*k+30"],
 [5, "p = 2*B.card+1", "p = 2*B.card+3"],
 [5, "8*(univ", "7*(univ"],
 [5, "4 ≤ L", "3 ≤ L"],
 [5, "Iic (N k)", "Iio (N k)"],
 [5, "u^2", "u^3"],
 [5, "3*L-1", "3*L-2"],
 [6, "C-1)/C", "C)/C"],
 [6, "W+2*m", "W+m"],
 [6, "C*T^2", "C*T^2+1"],
 [7, "(m+1)*L-1", "(m+1)*L-2"],
 [7, "(k+m), (min", "(k+m+1), (min"],
 [8, "HasBoundedGaps (D_A A)", "¬ HasBoundedGaps (D_A A)"],
 [9, "w < 3*L-1", "w ≤ 3*L-1"],
 [10, "C.J (k+1)", "C.J k"],
 [11, "d ≤ (r+1)*L", "d ≤ (r+2)*L"],
 [11, "∉ D_A", "∈ D_A"],
 [12, "∀ r : ℕ, ∃ R", "∀ r : ℕ, ∀ R"],
 [12, "erdos_332.answer R.sample", "¬ erdos_332.answer R.sample"],
 [12, "2*L-1", "2*L-2"],
 [13, "fun x => x-r", "fun x => x*r"],
 [14, "R.j k a", "R.j k a+1"],
 [15, "∀ s < L", "∀ s ≤ L"],
 [16, "2*(i+u)", "2*(i+u)+1"],
 [16, "t+1", "t+2"],
 [17, "2*k*m*T", "k*m*T"],
 [17, "k+m ≤ H", "k+m < H"],
 [18, "(m+1)*L-1", "(m+1)*L-2"],
 [19, "Signal A L m", "Signal A L (m+1)"],
 [20, "X a ∉ A", "X a ∈ A"],
 [20, "X a < y", "X a ≤ y"],
 [20, "y ≤ X a+p*L", "y < X a+p*L"],
 [20, "5*(p*L)+1", "5*(p*L)+2"],
 [21, "(p-m)*mixed", "(p-m+1)*mixed"],
 [21, "f B < (p*", "f B ≤ (p*"],
 [21, "∧ n ≤ p", "∧ n < p"],
 [22, "(m+1)*L-1", "(m+1)*L-2"],
 [23, "8*blanks", "4*blanks"],
 [23, "u^2", "u^3"],
 [23, "2*B.card+1", "2*B.card"],
 [24, "w < 3*L-1", "w ≤ 3*L-1"],
 [24, "∉ D_A A", "∈ D_A A"]
]


def mutants(audit):
    header = audit.split('example ',1)[0].strip()
    examples = audit.split('\nend\nend Erdos332')[0].split('\nexample ')[1:]
    require(len(examples)==25, 'example inventory')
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
    src,spans = mutants((wd/'PulseAudit.lean').read_text())
    (wd/'Changed.lean').write_text(src)
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(spans) or proc.stdout.count('error:')!=len(spans):
        raise RuntimeError(proc.stdout[:2500])
    for n,((line,err),(l,u)) in enumerate(zip(diagnostics,spans),1):
        require(l<=int(line)<=u and err.startswith('Type mismatch'),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def sources():
    files = {'Pulse.lean','PulseAudit.lean','PULSE.tex','PULSE.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded==files,'pulse files')
    plan = {'Criterion':ROOT/'Criterion.lean','Flux':ROOT/'flux/Flux.lean',
            'Score':ROOT/'flux/Score.lean', 'Pulse':HERE/'Pulse.lean',
            'PulseAudit':HERE/'PulseAudit.lean'}
    for mod,sha in {
        'Criterion':'8ae9709191f47e4b858d14d8b857ef6e0d27ab914d2838f1bcfd4bb4673be01a',
        'Flux':'9b49e7f3bd574c5d8b19ddf4d1a1c14e64324983420a1fd294707f0477820ee4',
        'Score':'e402bec2acef718bcdb1d7079d041cf6fc31ff0a2b82f47f60dc810fe183d18e'
    }.items():
        require(common.digest(plan[mod].read_bytes()) == sha,mod+' digest')
    common.check_ref((ROOT/'Criterion.lean').read_text()+'\n'+(ROOT/'flux/Flux.lean').read_text(),
                     (ROOT/'reference/332.lean.txt').read_text())
    imports = set()
    allowed = {'Criterion':[], 'Flux':['Criterion'], 'Pulse':['Score'], 'Score':['Flux'],
               'PulseAudit':['Pulse']}
    for mod,path in plan.items():
        src = path.read_text()
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', src, flags=re.S))
        require(not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            code),'unexpected declaration in '+mod)
        deps = re.findall(r'^import ([\w.]+)$',code,re.M)
        require([i for i in deps if not i.startswith('Mathlib.')] == allowed[mod],mod)
        imports.update(i for i in deps if i.startswith('Mathlib.'))
    body = (HERE/'Pulse.lean').read_text()
    names = []
    ns = ''
    for line in body.splitlines():
        if line.startswith('namespace '):
            ns = line.split()[1]
        if line.startswith('theorem '):
            names.append(ns+'.'+line.split()[1])
    audit = (HERE/'PulseAudit.lean').read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names)==len(set(names))==82,'public theorem list')
    require(len(mutants(audit)[1])==63,'mutation inventory')
    print('PASS source manifests, full FC signature, five modules and 82 public theorem names')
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
    with tempfile.TemporaryDirectory(prefix='pulse332-') as tmp:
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
            if mod=='PulseAudit':
                require(reports(p.stdout,names) and not reports('',names)
                        and not reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        # A fresh replay of the top module includes its entire import closure.
        sp.run(['leanchecker','--fresh','-v','PulseAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay of PulseAudit and all imports')


if __name__ == '__main__':
    main()
