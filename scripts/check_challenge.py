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
# Temporary local target for the whole reduction, including the direct
# packing estimate, the coupling and the one-copy reduction.
def part(name, start, stop):
    src = (root / "OrdinaryDesigns" / (name + ".lean")).read_text()
    i = src.index(start)
    return src[i:src.index(stop, i)]

expected += """end
end Designs

namespace Designs
open Finset
open scoped Classical
noncomputable section

variable {n k t h m : ℕ} {a : Schedule h}

"""
expected += part("Lists", "/-- One entry", "/-- (3.2)")
expected += part("Refill", "abbrev Batch", "def replenish")
expected += part("Demands", "def Divisible", "theorem remaining_divisible")
expected += part("Reduction", "abbrev Sample", "/-- The marks")
expected += "namespace Residual\n"
expected += part("Resources", "/-- A supply", "theorem Reliable.mono")
expected += part("Resources", "/-- Realize", "theorem fill_mono")
expected += part("Resources", "/-- Uniform estimate", "end\nend Designs.Residual")
expected += "end Residual\n\nnamespace Draw\n\n"
expected += part("DrawPrefix", "def through", "theorem through_mono")
expected += part("DrawPrefix", "def words", "theorem mem_words")
expected += part("Tape", "def tapes", "def space")
expected += "section\n"
expected += part("Replacement", "variable {α γ", "/-- Fixing one")
expected += "end\n\n"
expected += part("Checks", "/-- Checks on", "theorem couple")
expected += part("Checks", "end Draw", "theorem reserve_of_checks")
expected += """end

/-- Reduction of Lemma 2. Both missing inputs remain explicit. -/
theorem lemmaTwoReduction : Residual.UnitRows → SparseChecks → Prescribing := by
  sorry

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
