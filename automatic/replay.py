"""Short verification for the eight digit notes. Standard library only."""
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

MUTATIONS = [
    ("5 ≤ M :=", "4 ≤ M :="),
    ("x = z ∧ y = z :=", "x ≠ z ∧ y = z :="),
    ("433 ≤ d", "432 ≤ d"),
    ("d ≤ 436", "d ≤ 437"),
    ("window A (3*c-2).toNat", "window A (2*c-1).toNat"),
    ("x+y=2*z", "x+y=3*z"),
    ("t + 2*x ∈ A", "t + 3*x ∈ A"),
    ("z = 2*4^k + 2*x", "z = 2*4^k + 3*x"),
]


def audit_report(out, module, source):
    prefix, size = {"Odd": ("Odd", 36), "Canopy": ("Lifts", 7),
                    "DigitAudit": ("DigitAudit", 8), "CellWindow": ("CellWindow", 2),
                    "Carry332": ("Carry", 13), "Brown332": ("Brown", 6),
                    "CantorDigits": ("Cantor", 11), "CantorLower": ("Cantor", 6),
                    "CantorUpper": ("Cantor", 9), "CantorExact": ("Cantor", 3),
                    "CantorAudit": ("CantorAudit", 4),
                    "SplitDefs": ("Split", 5), "SplitUpper": ("Split", 8),
                    "SplitLower": ("Split", 8), "SplitAudit": ("SplitAudit", 3)}[module]
    names = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    require(len(set(names)) == len(names) == size, "report count")
    heads = out.strip().splitlines()
    if len(heads) != size:
        return False
    for line, name in zip(heads, names):
        priv = "_private."+module+".0." if "private theorem "+name+" " in source else ""
        start = "'" + priv + "Erdos332." + prefix + "." + name + "' "
        if not line.startswith(start):
            return False
        t = line[len(start):]
        if t == "does not depend on any axioms":
            continue
        m = re.fullmatch(r"depends on axioms: \[(.*)\]", t)
        if not m or not set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            return False
    return True


def sources():
    expected = set()
    for line in (HERE/"SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        p = HERE / name
        require(p.is_file() and not p.is_symlink() and p.resolve().parent == HERE
                and common.digest(p.read_bytes()) == h and name not in expected, name)
        expected.add(name)
    require(expected == {p.name for p in HERE.iterdir() if p.name not in
                         {"SHA256SUMS", "__pycache__"}}, "inventory")
    for p in HERE.glob("*.lean"):
        body = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern|run_cmd|opaque)\b", body), p.name)
    print("PASS inventory and Lean sources")


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    sources()
    for module in ("check332", "density332", "thinning", "cross_check",
                   "independent", "obstruction", "check_odd", "runs", "sharp", "periodic_check", "filters", "match"):
        sp.run([sys.executable, "-B", module+".py"], cwd=HERE, check=True)
    if args.checks_only:
        return
    modules = common.sources(not args.local_cache, core=True)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(PARENT, "lean", "--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="digits332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, modules, args.local_cache)
        wd = base/"fresh"
        wd.mkdir()
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [wd, *libs]))
        for name in ["Criterion", "Canopy", "Odd", "DigitAudit", "CellWindow",
                     "Brown332", "Carry332", "CantorDefs", "CantorDigits", "CantorUpper",
                     "CantorLower", "CantorExact", "CantorAudit",
                     "SplitDefs", "SplitUpper", "SplitLower", "SplitAudit"]:
            file = name+".lean"
            shutil.copyfile((PARENT if name == "Criterion" else HERE)/file, wd/file)
            body = (wd/file).read_text()
            t = sp.run([*common.FLAGS, "-o", name+".olean", file], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            print(t.stdout)
            require(t.returncode == 0, "source " + name)
            if name not in ("Criterion", "CantorDefs"):
                require(audit_report(t.stdout, name, body)
                        and not audit_report(t.stdout.replace("propext", "sorryAx", 1), name, body)
                        and not audit_report("", name, body), name + " reports")
        print("PASS 129 standard axiom reports and 30 report controls")
        raw = (wd/"DigitAudit.lean").read_text().split("#print axioms", 1)[0]
        for old, new in MUTATIONS:
            require(raw.count(old) == 1, "control ambiguous " + old)
            (wd/"Changed.lean").write_text(raw.replace(old, new))
            t = sp.run([*common.FLAGS, "Changed.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != 1 or not re.search(
                    r"error: (?:Application type mismatch|Type mismatch)", t.stdout):
                print(t.stdout)
                raise ValueError("unexpected control result for " + old)
            print("PASS type mismatch for", old, "->", new)
        # Reuse the public theorem, first with its exact statement and then
        # requesting a window shorter by one. Only the latter should fail.
        src = (wd/"CellWindow.lean").read_text()
        target = src.split("theorem transfer ", 1)[1].split(" := by", 1)[0]
        require(target.count("(C + 2) * M - 2") == 2, "transfer target")
        for shorten in (False, True):
            statement = target.replace("(C + 2) * M - 2", "(C + 2) * M - 3") if shorten else target
            stub = ("import CellWindow\nopen Erdos332 Erdos332.CellWindow\n"
                    "example " + statement + " := transfer hC hM hG h\n")
            (wd/"TransferCheck.lean").write_text(stub)
            t = sp.run([*common.FLAGS, "TransferCheck.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != int(shorten) or (shorten and "Type mismatch" not in t.stdout):
                print(t.stdout)
                raise ValueError("unexpected transfer control")
        print("PASS transfer statement, width reduced by one rejected")
        raw = (wd/"CantorAudit.lean").read_text().split("#print axioms", 1)[0]
        changes = [("1 + 3 * f (k-1)", "3 * f (k-1)"),
                   ("f (k-1)", "f k"),
                   ("t + f j ∈ A", "t + f (j+1) ∈ A"),
                   ("j < n + k ∧ t", "j ≤ n + k ∧ t"),
                   ("Set.Infinite {p", "Set.Finite {p"),
                   ("B ⊆ Set.range e", "Set.range e ⊆ B"),
                   ("¬ Width B (3", "¬ Width B (1 + 3"),
                   ("w n ≤ 2 *", "w n ≤ 3 *")]
        for old, new in changes:
            require(raw.count(old) == 1, "control ambiguous " + old)
            (wd/"ChangedCantor.lean").write_text(raw.replace(old, new))
            t = sp.run([*common.FLAGS, "ChangedCantor.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != 1 or not re.search(
                    r"error: (?:Application type mismatch|Type mismatch)", t.stdout):
                print(t.stdout)
                raise ValueError("unexpected control result for " + old)
            print("PASS type mismatch for", old, "->", new)
        raw = (wd/"SplitAudit.lean").read_text()
        sig = raw.split("theorem main ", 1)[1].split(" := by", 1)[0]
        anchor = ("import SplitAudit\nopen Erdos332\nexample " + sig +
                  " := SplitAudit.main f h0 he ho W\n")
        changes = [("6 ≤ W", "5 ≤ W"),
                   ("t + f i ∈ A", "t + f (i+2) ∈ A"),
                   ("b + 2*f i = t", "b + 3*f i = t"),
                   ("i + 2 ≤ L", "i + 3 ≤ L"),
                   ("Set.Infinite {p", "Set.Finite {p"),
                   ("p.2 ∈ A", "p.2 ∉ A"),
                   ("d < z + W", "d ≤ z + W")]
        for old, new in [("", ""), *changes]:
            require(not old or anchor.count(old) == 1, "control ambiguous " + old)
            (wd/"ChangedSplit.lean").write_text(anchor.replace(old, new))
            t = sp.run([*common.FLAGS, "ChangedSplit.lean"], cwd=wd,
                       text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            if t.returncode != int(bool(old)) or (old and not re.search(
                    r"error: (?:Application type mismatch|Type mismatch)", t.stdout)):
                print(t.stdout)
                raise ValueError("unexpected Split target " + old)
        print("PASS Split exact type and seven rejected changes")
        for module in ["DigitAudit", "CellWindow", "CantorAudit", "SplitAudit"]:
            sp.run(["leanchecker", "--fresh", "-v", module], cwd=wd, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    run()
