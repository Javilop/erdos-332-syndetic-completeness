#!/usr/bin/env python3
"""Replay the curved sampling test and the rationality classification from pinned Lean sources."""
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
 [1, "∃ B : ℕ", "∀ B : ℕ"],
 [1, "0 < B", "1 < B"],
 [1, "1 ≤ H", "2 ≤ H"],
 [1, "∀ N : ℕ", "∃ N : ℕ"],
 [1, "H ≤ v", "H < v"],
 [1, "32*v", "31*v"],
 [1, "0 < α", "1 < α"],
 [1, "ℝ)^2", "ℝ)^3"],
 [1, "j < r.den", "j ≤ r.den"],
 [1, "Hit A B N F k", "Hit A (B+1) N F k"],
 [1, "Hit A B N F (t + j*α)", "Hit A B N F (t - j*α)"],
 [2, "a ∈ A", "a ∉ A"],
 [2, "N ≤ a", "N < a"],
 [2, "F x ≤ a", "F x < a"],
 [2, "F x + B", "F x - B"],
 [3, "H * |", "(H+1) * |"],
 [3, "v*(x-y)", "v*(y-x)"],
 [3, "≤ v * |x-y|", "< v * |x-y|"],
 [4, "a ∈ A", "a ∉ A"],
 [4, "N ≤ b", "N < b"],
 [4, "(a:ℝ)-b-d", "(a:ℝ)-b+d"],
 [4, "< (B:ℝ) + 1/2", "≤ (B:ℝ) + 1/2"],
 [5, "z ≤ d", "z < d"],
 [5, "2*B", "2*B-1"],
 [5, "d ∈ D_A A", "d ∉ D_A A"],
 [6, "1 ≤ x → HasDerivAt f", "1 < x → HasDerivAt f"],
 [6, "HasDerivAt g (w x)", "HasDerivAt f (w x)"],
 [6, "M ≤ g t", "M < g t"],
 [6, "|w x| ≤ e", "w x ≤ e"],
 [6, "hi : Irrational α", "hi : ¬ Irrational α"],
 [6, "t = β + j*α", "t = β + j"],
 [6, "∃ y ∈ A", "∃ y ∉ A"],
 [6, "f t + B", "f t + B + 1"],
 [6, "Fits A B :=", "Fits A (B+1) :="],
 [7, "0 < B", "1 < B"],
 [7, "N ≤ a", "N < a"],
 [7, "u ≤ t", "u < t"],
 [7, "f t + B", "f t - B"],
 [7, "↔ Irrational α", "↔ ¬ Irrational α"],
 [8, "d ≤ (B:ℤ)", "d < (B:ℤ)"],
 [9, "x = β + j*α", "x = β + j"],
 [9, "a = ⌈x^c⌉₊", "a = ⌊x^c⌋₊"],
 [9, "x = i", "x = 2*i"],
 [9, "↔ Irrational α", "↔ ¬ Irrational α"],
 [9, "x^c", "x^(c+1)"],
 [10, "d < z +", "d ≤ z +"],
 [10, "2:ℕ", "1:ℕ"],
 [10, "Sequence c α β", "Sequence c α (β+1)"],
 [11, "k*x", "k*x+1"],
 [11, "β) k :=", "β) (k+1) :="],
 [12, "¬ Wide", "Wide"],
 [12, "Fits A B", "Fits A (B+1)"],
 [13, "j < r.den", "j ≤ r.den"],
 [13, "r.den < 2", "r.den < 1"],
 [13, "(t + j*α)", "(t - j*α)"],
 [14, "x^c", "x^(c+1)"],
]

def mutants(audit):
    header = audit.split('example ',1)[0].strip()
    examples = audit.split('\nend\nend Erdos332')[0].split('\nexample ')[1:]
    require(len(examples)==15, 'example inventory')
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
    src,spans = mutants((wd/'CurvesAudit.lean').read_text())
    (wd/'Changed.lean').write_text(src)
    proc = sp.run([*common.FLAGS,'Changed.lean'],cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    diagnostics = re.findall(r'^Changed.lean:(\d+):\d+: error: (.*)$',proc.stdout,re.M)
    if proc.returncode != 1 or len(diagnostics)!=len(spans) or proc.stdout.count('error:')!=len(spans):
        raise RuntimeError(proc.stdout[:2500])
    for n,((line,err),(l,u)) in enumerate(zip(diagnostics,spans),1):
        require(l<=int(line)<=u and err.startswith(('Type mismatch','Application type mismatch')),(n,line,err))
        print('PASS negative control',n,'rejected by type mismatch')


def sources():
    files = {'Curves.lean','CurvesAudit.lean','CURVES.tex','CURVES.pdf','README.md','audit.py','replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        sha,name = line.split('  ',1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == sha,name)
        recorded.add(name)
    require(recorded==files,'curves files')
    plan = {'Criterion':ROOT/'Criterion.lean','Curves':HERE/'Curves.lean',
            'CurvesAudit':HERE/'CurvesAudit.lean'}
    require(common.digest(plan['Criterion'].read_bytes()) ==
            '8ae9709191f47e4b858d14d8b857ef6e0d27ab914d2838f1bcfd4bb4673be01a','Criterion')
    common.check_ref(plan['Criterion'].read_text()+'\n'+plan['Curves'].read_text(),
                     (ROOT/'reference/332.lean.txt').read_text())
    imports = set()
    allowed = {'Criterion':[], 'Curves':['Criterion'], 'CurvesAudit':['Curves']}
    for mod,path in plan.items():
        src = path.read_text()
        code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', src, flags=re.S))
        require(not re.search(
            r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
            code),'unexpected declaration in '+mod)
        deps = re.findall(r'^import ([\w.]+)$',code,re.M)
        require([i for i in deps if not i.startswith('Mathlib.')] == allowed[mod],mod)
        imports.update(i for i in deps if i.startswith('Mathlib.'))
    body = (HERE/'Curves.lean').read_text()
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
    audit = (HERE/'CurvesAudit.lean').read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$',audit,re.M)
            and len(names)==len(set(names))==43,'public theorem list')
    require(len(mutants(audit)[1])==57,'mutation inventory')
    print('PASS source manifests, full FC signature, three modules and 43 public theorem names')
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
    with tempfile.TemporaryDirectory(prefix='curves332-') as tmp:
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
            if mod=='CurvesAudit':
                require(reports(p.stdout,names) and not reports('',names)
                        and not reports(p.stdout.replace('propext','sorryAx',1),names),mod)
        print('PASS',len(plan),'modules from source and',len(names),'axiom reports')
        mutate(wd)
        # A fresh replay of the top module includes its entire import closure.
        sp.run(['leanchecker','--fresh','-v','CurvesAudit'],cwd=wd,check=True)
        print('PASS fresh kernel replay of CurvesAudit and all imports')


if __name__ == '__main__':
    main()
