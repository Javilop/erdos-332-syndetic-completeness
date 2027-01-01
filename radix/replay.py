"""Replay the two-circle classification against the pinned ORBIT and FC definitions."""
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
MODULES = "RadSpan RadHole RadFill RadStep RadLoop RadPanel RadTrace RadTiles RadDigits RadCantor RadCarry RadScale RadDecision RadExact RadCode RadUniform RadDecimal RadLocal RadBridge RadGap RadInterval RadRange RadFactorial RadAudit".split()
CHANGES = [["Set.Infinite","Set.Finite"],
    ["z ≤ d","z < d"],
    ["d < z +","d ≤ z +"],
    ["(x / s.size i) % s.base i","(x / s.size i) % (s.base i+1)"],
    ["(∀ r, ∃ i ≥ r, s.J i)","(∃ r, ∀ i ≥ r, s.J i)"],
    ["s.base i+a=j+c","s.base i+a=j+c+1"],
    ["a=j+1+c","a=j+2+c"],
    ["then p else p+p","then p else p"],
    ["lap (s.size r+s.size r)","lap (s.size r+s.size r+1)"],
    ["accepts a r p = true","accepts a r p = false"],
    ["a.cost ≤ m","a.cost < m"],
    ["Radix.System.safe t k","Radix.System.safe t (k+1)"],
    ["width A m ↔ width s.cantor m","width A m ↔ width s.cantor (m+1)"],
    ["2 ≤ (w i).val","1 ≤ (w i).val"],
    ["p*h ≤ m+2*R := exact_single","p*h ≤ m+R := exact_single"],
    ["p*h ≤ m+2*R := exact_double","p*h < m+2*R := exact_double"],
    ["↔ q < 2*a :=","↔ q ≤ 2*a :="],
    [".R (2*r) :=",".R (2*r+1) :="],
    ["↔ 8 ≤ m :=","↔ 7 ≤ m :="],
    ["↔ 128 ≤ m :=","↔ 129 ≤ m :="],
    ["¬HasBoundedGaps","HasBoundedGaps"]]


def sources():
    files = {m+'.lean' for m in MODULES} | {'RADIX.tex', 'RADIX.pdf', 'README.md',
                                            'cantor.py', 'audit.py', 'replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == digest, name)
        recorded.add(name)
    require(recorded == files, 'radix manifest')
    existing, libs, _ = periodic.sources()
    # Only dependencies through OrbScale are needed. No previous answer is assumed.
    plan = {m: existing[m] for m in list(existing)[:17]}
    require(list(plan)[-1] == 'OrbScale', 'periodic dependencies')
    names = []
    for m in MODULES:
        src = HERE / (m+'.lean')
        body = src.read_text()
        imports = re.findall(r'^import ([\w.]+)$', body, re.M)
        require(imports and all(x in plan for x in imports), m)
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
                              body), 'unexpected keyword in '+m)
        if m != 'RadAudit':
            stack = []
            for line in body.splitlines():
                if line.startswith('namespace '):
                    stack.append(line.split()[1])
                elif line.startswith('end '):
                    require(stack.pop() == line.split()[1], 'namespace '+m)
                elif line.startswith('theorem '):
                    names.append('.'.join([*stack, line.split()[1]]))
            require(not stack, 'unclosed namespace '+m)
        plan[m] = src
    audit = plan['RadAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$', audit, re.M)
            and len(names) == len(set(names)) == 132, 'incomplete declaration list')
    require(len(plan) == 41 and len(CHANGES) == 21, 'replay size')
    for literal, _ in CHANGES:
        require(audit.count(literal) == 1, 'nonunique control '+literal)
    print('PASS radix manifest, module plan and list of public theorems')
    return plan, libs, names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-cache', type=Path)
    parser.add_argument('--checks-only', action='store_true')
    parser.add_argument('--lean-only', action='store_true')
    parser.add_argument('--quick', action='store_true', help='omit mutations and independent replay')
    args = parser.parse_args()
    require(__debug__, 'use Python without optimization')
    common.sources(not args.local_cache and not args.checks_only, core=True)
    plan, modules, names = sources()
    if not args.lean_only:
        sp.run([sys.executable, '-IBS', str(HERE/'audit.py')], check=True)
    if args.checks_only:
        return
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in
            common.run(ROOT, 'lean', '--version'), 'Lean revision')
    os.environ.update(LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='radix332-') as tmp:
        base = Path(tmp)
        libs = common.libraries(base, modules, args.local_cache)
        wd = base/'fresh'
        wd.mkdir()
        os.environ['LEAN_PATH'] = os.pathsep.join(map(str, [wd, *libs]))
        for mod, src in plan.items():
            shutil.copyfile(src, wd/src.name)
            t = sp.run([*common.FLAGS, '-o', mod+'.olean', src.name], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode:
                print(t.stdout)
                raise ValueError(mod)
            print('PASS', mod)
            if mod == 'RadAudit':
                require(periodic.reports(t.stdout, names) and not periodic.reports('', names)
                        and not periodic.reports(t.stdout.replace('propext', 'sorryAx', 1), names), mod)
        print('PASS 41 modules from source and 132 axiom reports')
        if not args.quick:
            common.mutate(wd, 'RadAudit', CHANGES)
            sp.run(['leanchecker', '--fresh', '-v', 'RadAudit'], cwd=wd, check=True)
            print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
