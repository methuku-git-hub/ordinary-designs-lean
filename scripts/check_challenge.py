"""Check that the independent challenge has the same source definitions."""
from pathlib import Path
from sys import argv
root = Path(__file__).resolve().parents[1]
shared = (root / "OrdinaryDesigns/Shared.lean").read_text()
main = (root / "OrdinaryDesigns/Main.lean").read_text()
expected = shared.replace("module\n","module\n\npublic import Mathlib.Analysis.SpecialFunctions.Log.Basic\npublic import Mathlib.Data.Finset.Prod\n",1)
# Keep the instance term used to elaborate the lighter shared module.
expected = expected.replace("(univ : Family n j).sup fun U => degree G U.val", """@Finset.sup ℕ (Face n j)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot univ (fun U => degree G U.val)""")
expected += "\n" + main[main.index("namespace Designs"):]
binomial = (root / 'OrdinaryDesigns/Binomial.lean').read_text()
window = (root / 'OrdinaryDesigns/Window.lean').read_text()
expected += "\n" + binomial[binomial.index("namespace Designs"):binomial.index("def byRank")]
expected += window[window.index("/-- Probability of fewer"):window.index("/-- The no-deficient-row")]
# The independent challenge imports no project theorems.
def part(name, start, stop):
    src = (root / "OrdinaryDesigns" / (name + ".lean")).read_text()
    i = src.index(start)
    return src[i:src.index(stop, i)]

expected += "open Filter Topology Real\n\n"
expected += part("Scales", "def logRows", "theorem rows_grow")
expected += part("ThresholdScale", "def scale", "theorem log_count_ratio")
expected += part("Threshold", "/-- On the complete host", "theorem pr_increasing")
expected += part("Sharp", "/-- Sharp threshold", "def SharpThresholdAt")
expected += """end

/-- Paper I, Lemma 2, prescribing a packing at the hitting times. -/
theorem lemmaTwo : Prescribing := by
  sorry

/-- Theorem 1 conditional on Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := by
  sorry

/-- Corollary 3 conditional on Theorem 1. -/
theorem corollaryThree : Ordinary → Window ∧ SharpThreshold := by
  sorry

end Designs
"""
path = root / "Challenge.lean"
if argv[1:] == ["--write"]:
    path.write_text(expected)
if path.read_text() != expected:
    raise SystemExit("Statement changed. Inspect the diff and regenerate the challenge.")
