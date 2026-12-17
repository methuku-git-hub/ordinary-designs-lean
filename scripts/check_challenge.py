"""Check that the independent challenge has the same source definitions."""
from pathlib import Path
from sys import argv
root = Path(__file__).resolve().parents[1]
shared = (root / "OrdinaryDesigns/Shared.lean").read_text()
main = (root / "OrdinaryDesigns/Main.lean").read_text()
expected = shared.replace("module\n","module\n\npublic import Mathlib.Analysis.SpecialFunctions.Log.Basic\n",1)
# Keep the instance term used to elaborate the lighter shared module.
expected = expected.replace("(univ : Family n j).sup fun U => degree G U.val", """@Finset.sup ℕ (Face n j)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot univ (fun U => degree G U.val)""")
expected += "\n" + main[main.index("namespace Designs"):]
binomial = (root / 'OrdinaryDesigns/Binomial.lean').read_text()
window = (root / 'OrdinaryDesigns/Window.lean').read_text()
expected += "\n" + binomial[binomial.index("namespace Designs"):binomial.index("def byRank")]
expected += window[window.index("/-- Probability of fewer"):window.index("/-- The no-deficient-row")]
expected += """end

/-- Theorem 1 conditional on Lemma 2. -/
theorem theoremOne : Prescribing → Ordinary := by
  sorry

/-- Corollary 3 conditional on Theorem 1. -/
theorem corollaryThree : Ordinary → Window := by
  sorry

end Designs
"""
path = root / "Challenge.lean"
if argv[1:] == ["--write"]:
    path.write_text(expected)
if path.read_text() != expected:
    raise SystemExit("Statement changed. Inspect the diff and regenerate the challenge.")
