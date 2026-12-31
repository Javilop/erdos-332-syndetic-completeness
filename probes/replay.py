"""Pinned build of both two-hit papers, with one shared Mathlib cache."""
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


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


old = load("prior_patch_checks", ROOT / "patches/replay.py")
common, require = old.common, old.require
NEW = "ProbeExact ProbeBands ProbeSparse ProbeDiagonal ProbeTernary ProbeJoint ProbePublic ProbeAudit".split()
EXTRA = "Mathlib.Algebra.BigOperators.Ring.Finset"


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
    require({p.stem for p in HERE.glob("*.lean")} == set(NEW), "Lean inventory")
    names = set()
    for mod in NEW:
        src = (HERE / (mod + ".lean")).read_text()
        body = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b", body), mod)
        require(re.findall(r"^namespace ([\w.]+)$", body, re.M) == ["Erdos332.Probe"], mod)
        deps = re.findall(r"^import ([\w.]+)$", body, re.M)
        require(deps and set(deps) <= set(old.PATCH + NEW[:NEW.index(mod)] + [EXTRA]), mod)
        names.update("Erdos332.Probe." + t for t in re.findall(r"^theorem (\w+)", body, re.M))
    audit = (HERE/"ProbeAudit.lean").read_text()
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(set(expected) == names and len(expected) == len(names) == 44, "theorem inventory")
    print("PASS new manifest and 44 declaration names")
    return expected


def reports(output, names):
    lines = output.strip().splitlines()
    if len(lines) != len(names):
        return False
    for line, name in zip(lines, names):
        if line == f"'{name}' does not depend on any axioms":
            continue
        if not old.reports(line, [name]):
            return False
    return True


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    prior = old.sources()
    names = sources()
    for script in [old.HERE/"controls.py", old.HERE/"cone_tests.py", HERE/"examples.py"]:
        sp.run([sys.executable, "-BS", script.name], cwd=script.parent, check=True)
    modules = common.sources(not args.local_cache and not args.checks_only, core=True)
    if args.checks_only:
        return
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(ROOT,"lean","--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="probes332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, sorted(set(modules) | {EXTRA}), args.local_cache)
        wd = base/"fresh"
        wd.mkdir()
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [wd, *libs]))
        for source, group in [(ROOT, old.ROOTS), (old.HERE, old.PATCH), (HERE, NEW)]:
            for mod in group:
                filename = mod + ".lean"
                shutil.copyfile(source/filename, wd/filename)
                t = sp.run([*common.FLAGS, "-o", mod+".olean", filename], cwd=wd,
                           text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
                if t.returncode:
                    print(t.stdout)
                    raise ValueError(mod)
                if mod in ("PatchAudit", "ProbeAudit"):
                    check, targets = (old.reports, prior) if mod == "PatchAudit" else (reports, names)
                    require(check(t.stdout, targets) and not check("", targets) and
                            not check(t.stdout.replace("propext", "sorryAx", 1), targets), mod)
            print("PASS", group[-1])
        print("PASS 41 modules and 199 axiom reports")
        raw = (wd/"PatchAudit.lean").read_text().split("#print axioms", 1)[0]
        for old_text, new_text in old.CASES:
            require(raw.count(old_text) == 1, "control ambiguous " + old_text)
            (wd/"Changed.lean").write_text(raw.replace(old_text, new_text))
            t = sp.run([*common.FLAGS, "Changed.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != 1 or not re.search(
                    r"error: (?:Application type mismatch|Type mismatch|Tactic .+ failed|Invalid argument|Invalid .*constructor|unsolved goals)", t.stdout):
                print(t.stdout)
                raise ValueError("unexpected control result for " + old_text)
        print("PASS 21 previous altered targets rejected")
        controls = load("probe_controls", HERE/"sensitivity.py")
        controls.run(wd, common.FLAGS)
        (wd/"Both.lean").write_text("import PatchAudit\nimport ProbeAudit\n")
        sp.run([*common.FLAGS, "-o", "Both.olean", "Both.lean"], cwd=wd, check=True)
        sp.run(["leanchecker", "--fresh", "-v", "Both"], cwd=wd, check=True)
        print("PASS fresh kernel replay of the joint import")


if __name__ == "__main__":
    run()
