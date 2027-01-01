"""Independent, single-thread replay of the periodic model answer."""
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
MODULES = "OrbColumns OrbInk OrbPath OrbShort OrbPhase OrbReel OrbPool OrbCover OrbOrbit OrbArc OrbTail OrbWord OrbExtract OrbLift OrbFinite OrbScale OrbAnswer OrbGraph OrbScan OrbPairs OrbIslands OrbExample OrbBridge OrbAudit".split()
CHANGES = [
    ("rowTest A h m", "¬ rowTest A h m"),
    ("rowTest A h m", "rowTest A h (m+1)"),
    ("Set.Infinite", "Set.Finite"),
    ("z ≤ d", "z < d"),
    ("d < z +", "d ≤ z +"),
    ("0 < p ∧ p ≤", "1 < p ∧ p ≤"),
    ("p ≤ limitPeriod", "p < limitPeriod"),
    ("∀ m, width A m → covers u p m", "∀ m, width A m → covers u p (m+1)"),
    ("m+m ≤ limitPeriod", "m ≤ limitPeriod"),
    ("2^25*q^20", "2^24*q^20"),
    ("2^25*q^20", "2^25*q^19"),
    ("t < 2*(Fintype.card V*p)+p", "t < 2*(Fintype.card V*p)"),
    ("t ≤ d ∧ d < t+m", "t ≤ d ∧ d ≤ t+m"),
    ("b y = true", "b y = false"),
    ("link E x y d", "link E y x d"),
    ("archipelago site g)) h 1", "archipelago site g)) h 2"),
    ("d ∈ D_A (archipelago site schedule)", "d ∉ D_A (archipelago site schedule)"),
]


def sources():
    files = {m+'.lean' for m in MODULES} | {'ORBIT.tex', 'ORBIT.pdf', 'README.md',
                                            'scanner.py', 'replay.py'}
    recorded = set()
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(name in files and name not in recorded and not (HERE/name).is_symlink()
                and common.digest((HERE/name).read_bytes()) == digest, name)
        recorded.add(name)
    require(recorded == files, 'orbit manifest')
    require(common.digest((ROOT/'Criterion.lean').read_bytes()) ==
            '8ae9709191f47e4b858d14d8b857ef6e0d27ab914d2838f1bcfd4bb4673be01a', 'Criterion')
    ref = (ROOT/'reference/332.lean.txt').read_text()
    criterion = (ROOT/'Criterion.lean').read_text()
    answer = (HERE/'OrbAnswer.lean').read_text()
    common.check_ref(criterion + '\n' + answer, ref)
    require('∃ m : ℕ, 0 < m ∧ ∀ h : ℕ, ∃ N : ℕ, prefixTest (bit A) h m N' in answer,
            'answer predicate')
    names = ['Erdos332.mem_iff']
    plan = {'Criterion': ROOT/'Criterion.lean'}
    leaves = re.findall(r'^import (Mathlib\.[\w.]+)$', criterion, re.M)
    for m in MODULES:
        src = HERE/(m+'.lean')
        body = src.read_text()
        imports = re.findall(r'^import ([\w.]+)$', body, re.M)
        require(imports and all(x in plan or x.startswith('Mathlib.') for x in imports), m)
        leaves.extend(x for x in imports if x.startswith('Mathlib.'))
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b',
                              body), 'unexpected keyword in '+m)
        if m != 'OrbAudit':
            stem = 'Erdos332.' + ('' if m == 'OrbAnswer' else 'Orbit.')
            names.extend(stem+t for t in re.findall(r'^theorem ([\w.]+)', body, re.M))
        plan[m] = src
    audit = plan['OrbAudit'].read_text()
    require(names == re.findall(r'^#print axioms ([\w.]+)$', audit, re.M)
            and len(names) == len(set(names)) == 109, 'incomplete declaration list')
    require(len(plan) == 25 and len(CHANGES) == 17, 'replay size')
    for literal, _ in CHANGES:
        require(audit.count(literal) == 1, 'nonunique control '+literal)
    print('PASS reference, answer, manifests, module plan and theorem list')
    return plan, sorted(set(leaves)), names


def reports(text, names):
    lines = text.strip().splitlines()
    if len(lines) != len(names):
        return False
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        lead = f"'{name}' depends on axioms: ["
        if not (line.startswith(lead) and line.endswith(']') and
                set(line[len(lead):-1].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}):
            return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-cache', type=Path)
    parser.add_argument('--checks-only', action='store_true')
    args = parser.parse_args()
    require(__debug__, 'use Python without optimization')
    common.sources(not args.local_cache and not args.checks_only, core=True)
    plan, modules, names = sources()
    sp.run([sys.executable, '-IBS', str(HERE/'scanner.py'), '--test'], check=True)
    if args.checks_only:
        return
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in
            common.run(ROOT, 'lean', '--version'), 'Lean revision')
    os.environ.update(LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='orbit332-') as tmp:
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
            if mod == 'OrbAudit':
                require(reports(t.stdout, names) and not reports('', names)
                        and not reports(t.stdout.replace('propext', 'sorryAx', 1), names), mod)
        print('PASS 25 modules from source and 109 axiom reports')
        common.mutate(wd, 'OrbAudit', CHANGES)
        sp.run(['leanchecker', '--fresh', '-v', 'OrbAudit'], cwd=wd, check=True)
        print('PASS fresh kernel replay')


if __name__ == '__main__':
    main()
