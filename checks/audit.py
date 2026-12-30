"""Check package revisions and the two public types, then inspect Lean's output."""
import json
from pathlib import Path
import re
import subprocess


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


packages = Path(".lake/packages")
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    repo = packages / pkg["name"]
    if git(repo, "rev-parse", "HEAD") != pkg["rev"] or git(repo, "status", "--porcelain", "-uno"):
        raise SystemExit(f"Dependency differs from pin: {repo}")

fc = packages / "formal_conjectures"
problem = "FormalConjectures/ErdosProblems/568.lean"
definitions = "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean"
for path, blob in [
    (problem, "6e825c9faa79cf4debe17dd0338d28fff6e90417"),
    (definitions, "d516f2285db09396afb0d1e70170c5df8fd2af80"),
]:
    if git(fc, "hash-object", path) != blob:
        raise SystemExit(f"Upstream file differs from pin: {path}")

check = Path("checks/Statements.lean")
source = check.read_text()
statement = (fc / problem).read_text().split("theorem erdos_568 :", 1)[1]
clique = statement[statement.index("(∃ c₂"):statement.index("G.IsRamseySizeLinear")].strip()
if clique not in source:
    raise SystemExit("Expected the pinned quadratic hypothesis verbatim")
print("Package revisions, upstream blobs and clique hypothesis match.", flush=True)

output = subprocess.check_output(["lake", "env", "lean", str(check)], text=True)
print(output, end="")
names = {"finite_forcing", "few_neighbors", "two_scale", "threshold_of_test",
         "degeneracy", "erdos_568_partial", "linear_of_two_scale"}
records = re.findall(r"'E568\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", output)
if len(records) != len(names) or {name for name, _ in records} != names:
    raise SystemExit("Incomplete axiom report")
for name, axioms in records:
    if set(axioms.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
