"""Replay the digit union criterion against the pinned ORBIT and FC definitions."""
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
spec = importlib.util.spec_from_file_location('radix', ROOT / 'radix' / 'replay.py')
radix = importlib.util.module_from_spec(spec)
spec.loader.exec_module(radix)
periodic = radix.periodic
common = periodic.common
require = common.require
MODULES = "MixFamily MixMargin MixLift MixSeam MixPositive MixDead MixMissing MixSplit MixHoles MixMain MixCode MixPeriod MixOctal MixWidth MixMoving MixEqual MixStable MixAudit".split()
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
    "d < z +",
    "d ≤ z +"
  ],
  [
    "f.base t - 1 ∉",
    "f.base t - 2 ∉"
  ],
  [
    "e ∈ f.digit j n",
    "e ∈ f.digit i n"
  ],
  [
    "0 < e ∧",
    "0 ≤ e ∧"
  ],
  [
    "(x:ℤ)-y+f.base n*c",
    "(x:ℤ)+y+f.base n*c"
  ],
  [
    "(x/(build s).P n)",
    "(x/((build s).P n+1))"
  ],
  [
    "finiteTest s r p = true",
    "finiteTest s r p = false"
  ],
  [
    "∃ i j, f.live i j ∧",
    "∃ i j, f.live i i ∧"
  ],
  [
    "h (f.P r) := f.scale",
    "h (f.P r + 1) := f.scale"
  ],
  [
    "ℤ)*z ∈",
    "ℤ)*z+1 ∈"
  ],
  [
    "e ≤ m → ∀ q",
    "e < m → ∀ q"
  ],
  [
    "∀ n, f.prefixWidth m n",
    "∃ n, f.prefixWidth m n"
  ],
  [
    "g.common false true n",
    "g.common false false n"
  ],
  [
    "B+2*R",
    "B+R"
  ],
  [
    "(x:ℤ)-y=z :=\n  ordinary",
    "(x:ℤ)+y=z :=\n  ordinary"
  ],
  [
    "∀ N, ∃ n ≥ N, w n=true",
    "∃ N, ∀ n ≥ N, w n=true"
  ],
  [
    "(pair w).numbers = Set.univ",
    "(pair w).numbers = ∅"
  ],
  [
    "∃ i, (pair v).diff i i z",
    "∀ i, (pair v).diff i i z"
  ],
  [
    "moving (pair w).numbers 1 0",
    "moving (pair w).numbers 0 0"
  ],
  [
    "(k : near (pair w).numbers A R)",
    "(k : near A (pair w).numbers R)"
  ]
]


def sources():
    files = {m+'.lean' for m in MODULES} | {'UNIONS.tex', 'UNIONS.pdf', 'README.md',
                                            'unions.py', 'audit.py', 'replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == digest, name)
        recorded.add(name)
    require(recorded == files, 'unions manifest')
    existing, libs, _ = radix.sources()
    # Load exactly the transitive dependencies through RadBridge. No prior audits.
    needed = {'RadBridge'}
    for module, path in reversed(existing.items()):
        if module in needed:
            needed.update(re.findall(r'^import (\w+)$', path.read_text(), re.M))
    plan = {m:path for m,path in existing.items() if m in needed}
    require(list(plan)[-1] == 'RadBridge', 'radix dependencies')
    names = []
    for m in MODULES:
        src = HERE / (m+'.lean')
        body = src.read_text()
        imports = re.findall(r'^import ([\w.]+)$', body, re.M)
        require(imports and all(x in plan for x in imports), m)
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b',
                              body), 'unexpected keyword in '+m)
        if m != 'MixAudit':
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
    audit = plan['MixAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$', audit, re.M)
            and len(names) == len(set(names)) == 68, 'incomplete declaration list')
    require(len(plan) == 53 and len(CHANGES) == 22, 'replay size')
    for literal, _ in CHANGES:
        require(audit.count(literal) == 1, 'nonunique control '+literal)
    print('PASS unions manifest, module plan and list of public theorems')
    return plan, libs, names


def negative_checks(wd):
    audit = (wd / 'MixAudit.lean').read_text().split('#print axioms', 1)[0].strip()
    imports, body = audit.split('/-!', 1)
    body = '/-!' + body
    # Fresh namespace scopes in one Lean process. Each target has to fail once
    # in its own line range and with the expected kind of diagnostic.
    variants = [body.replace(a,b) for a,b in CHANGES]
    block = body.count('\n')+2
    require(all(v.count('\n')+2 == block for v in variants), 'altered line ranges')
    (wd/'Altered.lean').write_text(imports+'\n\n'.join(variants)+'\n')
    t = sp.run([*common.FLAGS,'Altered.lean'], cwd=wd, text=True,
               stdout=sp.PIPE, stderr=sp.STDOUT)
    messages = re.findall(r'^Altered.lean:(\d+):\d+: error: (.*)$', t.stdout, re.M)
    if t.returncode != 1 or len(messages) != len(CHANGES) or t.stdout.count('error:') != len(CHANGES):
        raise RuntimeError(t.stdout[:2000])
    for n, (line, err) in enumerate(messages, 1):
        wanted = 'Application type mismatch' if n in (4,15,22) else 'Type mismatch'
        part = (int(line)-1-imports.count('\n'))//block+1
        require(part == n and err.startswith(wanted), (n,line,err))
        print('PASS altered target', n, repr(CHANGES[n-1][0]), 'rejected by type mismatch')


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
    with tempfile.TemporaryDirectory(prefix='unions332-') as tmp:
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
            if mod == 'MixAudit':
                require(periodic.reports(t.stdout, names) and not periodic.reports('', names)
                        and not periodic.reports(t.stdout.replace('propext', 'sorryAx', 1), names), mod)
        print('PASS 53 modules from source and 68 axiom reports')
        if not args.quick:
            negative_checks(wd)
            sp.run(['leanchecker', '--fresh', '-v', 'MixAudit'], cwd=wd, check=True)
            print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
