"""Replay the quantitative theorems with Lean 4.36 and Python 3.10+."""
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
spec = importlib.util.spec_from_file_location("locality", ROOT / "locality/replay.py")
locality = importlib.util.module_from_spec(spec)
spec.loader.exec_module(locality)
common, probes, require = locality.common, locality.probes, locality.require
EXTRA = "WallCover WallValue WallSharp WallRange WallAudit".split()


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
    for mod, parent in zip(EXTRA, ["CoreAudit"] + EXTRA):
        src = (HERE / (mod + ".lean")).read_text()
        body = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b", body), mod)
        require(re.findall(r"^namespace ([\w.]+)$", body, re.M) == ["Erdos332.Probe"], mod)
        require(re.findall(r"^import ([\w.]+)$", body, re.M) == [parent], mod)
        names.extend("Erdos332.Probe." + t for t in re.findall(r"^theorem (\w+)", body, re.M))
    audit = (HERE/"WallAudit.lean").read_text()
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(expected == names and len(set(names)) == len(names) == 27, "theorem list")
    print("PASS quantitative manifest and 27 declaration names")
    return expected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    locality.old.sources()
    probes.sources()
    locality.sources()
    names = sources()
    plan = locality.build_plan()
    plan.update({mod: HERE / (mod + ".lean") for mod in EXTRA})
    require(len(plan) == 51, "dependency closure")
    sp.run([sys.executable, "-IBS", "examples.py"], cwd=HERE, check=True)
    modules = common.sources(not args.local_cache and not args.checks_only, core=True)
    if args.checks_only:
        return
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(ROOT,"lean","--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="bound332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, sorted(set(modules) | {probes.EXTRA}), args.local_cache)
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
            if mod == "WallAudit":
                require(probes.reports(t.stdout, names)
                        and not probes.reports("", names) and not probes.reports(
                            t.stdout.replace("propext", "sorryAx", 1), names), mod)
        print("PASS 51 modules from source and 27 new axiom reports")
        probes.load("wall_controls", HERE/"wall_controls.py").run(wd, common.FLAGS)
        sp.run(["leanchecker", "--fresh", "-v", "WallAudit"], cwd=wd, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    main()
