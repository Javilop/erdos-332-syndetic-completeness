"""Replay the prefix-quota theorems with Lean 4.36 and Python 3.10+."""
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
spec = importlib.util.spec_from_file_location("probes", ROOT / "probes/replay.py")
probes = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probes)
common, require, old = probes.common, probes.require, probes.old
EXTRA = "QuotaBase QuotaSelect QuotaTrack QuotaFinite QuotaTheorem QuotaGrid QuotaMajority QuotaCover QuotaEdges QuotaMachine QuotaMarks QuotaRange QuotaPalette QuotaSeparation QuotaReduction QuotaMove QuotaRule QuotaUniversal QuotaSlots QuotaAudit".split()
IMPORTS = {'QuotaAudit': ['QuotaSlots'],
 'QuotaBase': ['Criterion', 'Mathlib.Tactic.Linarith', 'Mathlib.Tactic.Ring'],
 'QuotaCover': ['QuotaMajority'],
 'QuotaEdges': ['QuotaCover'],
 'QuotaFinite': ['QuotaTrack'],
 'QuotaGrid': ['QuotaTheorem'],
 'QuotaMachine': ['QuotaEdges'],
 'QuotaMajority': ['QuotaGrid'],
 'QuotaMarks': ['QuotaMachine'],
 'QuotaMove': ['QuotaReduction'],
 'QuotaPalette': ['QuotaRange'],
 'QuotaRange': ['QuotaMarks'],
 'QuotaReduction': ['QuotaSeparation'],
 'QuotaRule': ['QuotaMove'],
 'QuotaSelect': ['QuotaBase'],
 'QuotaSeparation': ['QuotaPalette'],
 'QuotaSlots': ['QuotaUniversal'],
 'QuotaTheorem': ['QuotaFinite'],
 'QuotaTrack': ['QuotaSelect'],
 'QuotaUniversal': ['QuotaRule']}

def build_plan():
    dirs = {m:directory for directory,mods in [(ROOT,old.ROOTS), (old.HERE,old.PATCH),
            (probes.HERE,probes.NEW), (HERE,EXTRA)] for m in mods}
    done, stack = {}, set()

    def visit(mod):
        if mod in done or mod.startswith("Mathlib."):
            return
        require(mod in dirs and mod not in stack, mod)
        stack.add(mod)
        p = dirs[mod] / (mod + ".lean")
        for dep in re.findall(r"^import ([\w.]+)$", p.read_text(), re.M):
            visit(dep)
        stack.remove(mod)
        done[mod] = p

    visit("QuotaAudit")
    require(len(done) == 21 and set(EXTRA) <= set(done), "dependency closure")
    return done


def sources():
    files = set()
    for row in (HERE/"SHA256SUMS").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = HERE / name
        require(p.is_file() and not p.is_symlink() and p.resolve().parent == HERE
                and common.digest(p.read_bytes()) == h and name not in files, name)
        files.add(name)
    require(files == {p.name for p in HERE.iterdir() if p.name not in
                      {"SHA256SUMS", "__pycache__"}}, "inventory")
    require({p.stem for p in HERE.glob("*.lean")} == set(EXTRA), "Lean inventory")
    names = []
    for mod in EXTRA:
        src = (HERE / (mod + ".lean")).read_text()
        body = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b", body), mod)
        require(re.findall(r"^namespace ([\w.]+)$", body, re.M) == ["Erdos332.Quota"], mod)
        require(re.findall(r"^import ([\w.]+)$", body, re.M) == IMPORTS[mod], mod)
        names.extend("Erdos332.Quota." + t for t in re.findall(r"^theorem ([\w.]+)", body, re.M))
    audit = (HERE/"QuotaAudit.lean").read_text()
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(expected == names and len(set(names)) == len(names) == 127, "theorem list")
    print("PASS prefix-quota manifest and 127 declaration names")
    return expected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    names = sources()
    plan = build_plan()
    common.sources(not args.local_cache and not args.checks_only, core=True)
    common.check_ref((ROOT / "Criterion.lean").read_text() + (HERE / "QuotaCover.lean").read_text(),
                     (ROOT / "reference/332.lean.txt").read_text())
    print("PASS QuotaCover against the pinned question signature")
    if args.checks_only:
        return
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(ROOT,"lean","--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="quotas332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, sorted({m for d in IMPORTS.values() for m in d if m.startswith("Mathlib.")} |
                                           set(re.findall(r"^import (Mathlib\.[\w.]+)$", plan["Criterion"].read_text(), re.M))), args.local_cache)
        wd = base/"fresh"
        wd.mkdir()
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [wd, *libs]))
        for mod, src in plan.items():
            shutil.copyfile(src, wd/src.name)
            t = sp.run([*common.FLAGS, "-o", mod+".olean", src.name], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode:
                print(t.stdout)
                raise ValueError(mod)
            if mod in EXTRA:
                print("PASS", mod)
            if mod == "QuotaAudit":
                require(probes.reports(t.stdout, names)
                        and not probes.reports("", names) and not probes.reports(
                            t.stdout.replace("propext", "sorryAx", 1), names), mod)
        print("PASS 21 modules from source and 127 new axiom reports")
        probes.load("quota_controls", HERE/"controls.py").run(wd, common.FLAGS)
        sp.run(["leanchecker", "--fresh", "-v", "QuotaAudit"], cwd=wd, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    main()
