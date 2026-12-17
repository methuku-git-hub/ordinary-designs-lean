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
# Compare the full reduction to the reserve construction in section 9.2.
# The independent challenge imports no project theorems.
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
expected += part("Demands", "def Divisible", "theorem remaining_divisible")
expected += "namespace Residual\n"
expected += part("Resources", "/-- A supply", "theorem Reliable.mono")
expected += part("Resources", "/-- Realize", "theorem fill_mono")
expected += part("Absorb", "/-- Zero-one demand", "/-- A packing already")
expected += part("Absorb", "/-- Part (b)", "theorem debit_extension")
expected += part("ReserveStep", "/-- A complex", "/-- After the reserve")
expected += "end Residual\n\nnamespace Extension\n"
expected += part("Options", "/-- Except for the requested", "def fanout")
expected += "end Extension\n\nnamespace Link\n"
expected += part("FaceBudget", "/-- H contains", "theorem live_down")
expected += "end Link\n\nnamespace Reserve\nopen Link Extension Residual\n"
expected += part("ReserveData", "def layer", "theorem small_few")
expected += part("ReserveData", "/-- The portion", "theorem data_mono")
expected += part("ReserveData", "/-- Reserve construction", "def Supplies")
expected += "end Reserve\n\nnamespace Link\nopen Reserve\n"
expected += part("ComplexInduction", "/-- Exactly the reserve", "/-- Induction on")
expected += "end Link\n\n"
expected += """end

/-- Paper I, Lemma 2 reduced to the higher-strength reserve construction. -/
theorem lemmaTwoReduction : Link.Reserves → Prescribing := by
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
