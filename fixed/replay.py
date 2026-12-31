"""Replay the fixed density theorem with Lean 4.36 and Python 3.10+."""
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
spec = importlib.util.spec_from_file_location("absolute", ROOT / "absolute/replay.py")
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
baseq = prior.baseq
common, require, probes = prior.common, prior.require, prior.probes
EXTRA = "FixTick FixCalendar FixBound FixFold FixBank FixApprox FixSearch FixCover FixEscape FixMarkers FixLimit FixGrid FixNegative FixAlarm FixSharp FixLibrary FixProjection FixMaximal FixCompose FixEffective FixSimultaneous FixEnvelope FixCofinal FixTopology FixUniform FixDiagonal FixPeriodic FixFinder FixEvents FixLaw FixRisk FixAlmost FixIssue FixAudit".split()
IMPORTS = {'FixAlarm': ['FixNegative'],
 'FixAlmost': ['FixRisk'],
 'FixApprox': ['FixBank', 'LawChoice'],
 'FixAudit': ['FixIssue'],
 'FixBank': ['FixFold'],
 'FixBound': ['FixCalendar'],
 'FixCalendar': ['FixTick'],
 'FixCofinal': ['FixEnvelope'],
 'FixCompose': ['FixMaximal'],
 'FixCover': ['FixSearch', 'FixBound'],
 'FixDiagonal': ['FixUniform'],
 'FixEffective': ['FixCompose'],
 'FixEnvelope': ['FixSimultaneous'],
 'FixEscape': ['FixCover'],
 'FixEvents': ['FixFinder'],
 'FixFinder': ['FixPeriodic'],
 'FixFold': ['FixBound'],
 'FixGrid': ['FixLimit'],
 'FixIssue': ['FixAlmost'],
 'FixLaw': ['FixEvents',
            'Mathlib.MeasureTheory.OuterMeasure.BorelCantelli',
            'Mathlib.MeasureTheory.Measure.Typeclasses.Probability',
            'Mathlib.MeasureTheory.Measure.Real',
            'Mathlib.MeasureTheory.Measure.Continuity',
            'Mathlib.Analysis.SpecificLimits.Basic'],
 'FixLibrary': ['FixSharp'],
 'FixLimit': ['FixMarkers'],
 'FixMarkers': ['FixEscape'],
 'FixMaximal': ['FixProjection'],
 'FixNegative': ['FixGrid'],
 'FixPeriodic': ['FixDiagonal'],
 'FixProjection': ['FixLibrary'],
 'FixRisk': ['FixLaw'],
 'FixSearch': ['FixApprox'],
 'FixSharp': ['FixAlarm'],
 'FixSimultaneous': ['FixEffective'],
 'FixTick': ['LawDirect', 'Mathlib.Computability.Halting'],
 'FixTopology': ['FixCofinal',
                 'Mathlib.Topology.Clopen',
                 'Mathlib.Topology.Constructions.SumProd'],
 'FixUniform': ['FixTopology']}

def build_plan():
    closure = prior.build_plan()
    plan = {m: closure[m] for m in "Criterion QuotaBase QuotaSelect QuotaTrack QuotaFinite LawSite LawForm LawEarn LawPlenty LawCeiling LawSwitch LawClock LawWidth LawDirect LawPairs LawBlind LawChoice".split()}
    for mod in EXTRA:
        plan[mod] = HERE / (mod + ".lean")
    require(len(plan) == 51, "fixed closure")
    return plan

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
        require(re.findall(r"^namespace ([\w.]+)$", body, re.M) == ["Erdos332.Quota.Law.Fixed"], mod)
        require(re.findall(r"^import ([\w.]+)$", body, re.M) == IMPORTS[mod], mod)
        names.extend("Erdos332.Quota.Law.Fixed." + t for t in re.findall(r"^theorem ([\w.]+)", body, re.M))
    audit = (HERE/"FixAudit.lean").read_text()
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(expected == names and len(set(names)) == len(names) == 207, "theorem list")
    print("PASS fixed manifest and 207 declaration names")
    return expected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-cache", type=Path)
    parser.add_argument("--checks-only", action="store_true")
    args = parser.parse_args()
    require(__debug__, "use Python without optimization")
    baseq.sources()
    prior.sources()
    names = sources()
    plan = build_plan()
    common.sources(not args.local_cache and not args.checks_only, core=True)
    common.check_ref((ROOT / "Criterion.lean").read_text() + (HERE / "FixTopology.lean").read_text(),
                     (ROOT / "reference/332.lean.txt").read_text())
    print("PASS FixTopology against the pinned question signature")
    sp.run([sys.executable, "-IBS", str(HERE / "columns.py"), "--test"], check=True)
    if args.checks_only:
        return
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in
            common.run(ROOT,"lean","--version"), "Lean revision")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="fixed332-") as tmp:
        base = Path(tmp)
        libs = common.libraries(base, sorted({m for d in [*baseq.IMPORTS.values(), *prior.IMPORTS.values(), *IMPORTS.values()] for m in d if m.startswith("Mathlib.")} |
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
            if mod == "FixAudit":
                require(probes.reports(t.stdout, names)
                        and not probes.reports("", names) and not probes.reports(
                            t.stdout.replace("propext", "sorryAx", 1), names), mod)
        print("PASS 51 modules from source and 207 new axiom reports")
        sp.run([sys.executable, "-IBS", str(HERE / "columns.py"), "--lean"], cwd=wd, check=True)
        probes.load("fixed_controls", HERE/"controls.py").run(wd, common.FLAGS)
        sp.run(["leanchecker", "--fresh", "-v", "FixAudit"], cwd=wd, check=True)
        print("PASS fresh kernel replay")


if __name__ == "__main__":
    main()
