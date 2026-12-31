"""Isolated build of the patch criterion. Python 3.10+ and the pinned Lean release."""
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
PARENT = HERE.parent
spec = importlib.util.spec_from_file_location("common_checker", PARENT / "verify.py")
common = importlib.util.module_from_spec(spec)
spec.loader.exec_module(common)
require = common.require
ROOTS = "Criterion Pairs Reduction Borel Diagonal Sparse Results".split()
PATCH = """Patch PatchLevel PatchDigits PatchSlab PatchSpectrum PatchSignals
PatchMap PatchOptimal PatchStrict PatchBoundary PatchBlocks PatchAligned
PatchSparse PatchController PatchTransfer PatchSample PatchClique PatchRamsey
PatchMajority PatchHalf PatchQuotas PatchIslands PatchUniversal PatchSpans
PatchTriples PatchAudit""".split()
CASES = [
    ("2 ≤ {x | x ∈ F ∧ t+x ∈ A}.ncard", "1 ≤ {x | x ∈ F ∧ t+x ∈ A}.ncard"),
    ("2 ≤ J ∧ ∃ q, ∀ N", "1 ≤ J ∧ ∃ q, ∀ N"),
    ("(H+1)/2 < J", "(H+1)/2 ≤ J"),
    ("p d = q) ∧ 3^q ≤ M", "p d = q) ∧ 3^q < M"),
    ("∃ d : ℕ, ∀ N, ∃ F ∈ P", "∀ N, ∃ d : ℕ, ∃ F ∈ P"),
    ("∃ i, fixedSpan (P i) (T i)", "∀ i, fixedSpan (P i) (T i)"),
    ("¬R x.sqrt y.sqrt", "R x.sqrt y.sqrt"),
    ("peak : ∀ N, ∃ n ≥ N,", "peak : ∃ N, ∃ n ≥ N,"),
    ("d < z+(M:ℤ) :=\n  sound", "d ≤ z+(M:ℤ) :=\n  sound"),
    ("cap : ∃ N, ∀ n ≥ N", "cap : ∃ N, ∃ n ≥ N"),
    ("level k (certificate k)", "level k (certificate (k+1))"),
    ("¬level k Qᶜ", "¬level k Q"),
    ("width (ones (F x)) n ≤ k", "width (ones (F x)) n < k"),
    ("PiThree boundedTest", "PiThree boundedTestᶜ"),
    ("words (ones x) n ≤ k", "words (ones x) n ≤ k + 1"),
    ("width (ones (F x)) n ≤ g n", "width (ones (F x)) n < g n"),
    ("N ≤ n → words (ones (F x)) n ≤ g n", "N ≤ n → words (ones (F x)) n < g n"),
    ("¬ PiThree Q :=", "PiThree Q :="),
    ("¬ (∀ N, ∃ s ≥ N, Y (i,s) = true)", "(∀ N, ∃ s ≥ N, Y (i,s) = true)"),
    ("3^s ≤ M :=", "3^s < M :="),
    ("∀ m ≥ s, Y (i,m) = false", "∀ m > s, Y (i,m) = false"),
]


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
    require({p.stem for p in HERE.glob("*.lean")} == set(PATCH), "Lean inventory")
    names = set()
    for mod in PATCH:
        src = (HERE / (mod + ".lean")).read_text()
        body = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b", body), mod)
        ns = re.findall(r"^namespace ([\w.]+)$", body, re.M)
        require(len(ns) == 1, mod)
        names.update(ns[0] + "." + t for t in re.findall(r"^theorem (\w+)", body, re.M))
    audit = (HERE / "PatchAudit.lean").read_text()
    fc = (PARENT / "reference/332.lean.txt").read_text()
    for signature in ("def erdos_332.answer : Set ℕ → Prop :=",
                      "theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :="):
        require(signature in fc and signature in audit, "Formal Conjectures signature")
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(set(expected) == names and len(expected) == len(names) == 155, "axiom report list")
    print("PASS source manifest and declaration inventory")
    return expected


def reports(output, names):
    lines = output.strip().splitlines()
    if len(lines) != len(names):
        return False
    for line, name in zip(lines, names):
        match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[(.*)\]", line)
        if not match or not set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            return False
    return True


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    names = sources()
    sp.run([sys.executable, "-BS", "controls.py"], cwd=HERE, check=True)
    sp.run([sys.executable, "-BS", "cone_tests.py"], cwd=HERE, check=True)
    modules = common.sources(not args.local_cache and not args.checks_only, core=True)
    if args.checks_only:
        return
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(PARENT,"lean","--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="patch332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, modules, args.local_cache)
        wd = base/"fresh"
        wd.mkdir()
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [wd, *libs]))
        for mod in ROOTS + PATCH:
            filename = mod + ".lean"
            shutil.copyfile((PARENT if mod in ROOTS else HERE)/filename, wd/filename)
            t = sp.run([*common.FLAGS, "-o", mod+".olean", filename], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode:
                print(t.stdout)
                raise ValueError(mod)
            if mod == "PatchAudit":
                require(reports(t.stdout, names)
                        and not reports(t.stdout.replace("propext","sorryAx",1), names)
                        and not reports("",names), "standard axiom reports")
        print("PASS 33 modules and 155 axiom reports")
        raw = (wd/"PatchAudit.lean").read_text().split("#print axioms", 1)[0]
        for old, new in CASES:
            require(raw.count(old) == 1, "control ambiguous " + old)
            (wd/"Changed.lean").write_text(raw.replace(old,new))
            t = sp.run([*common.FLAGS, "Changed.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != 1 or not re.search(
                    r"error: (?:Application type mismatch|Type mismatch|Tactic .+ failed|Invalid argument|Invalid .*constructor|unsolved goals)", t.stdout):
                print(t.stdout)
                raise ValueError("unexpected control result for " + old)
            print("PASS altered target rejected", old)
        sp.run(["leanchecker", "--fresh", "-v", "PatchAudit"], cwd=wd, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    run()
