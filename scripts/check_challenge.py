"""Check that the independent challenge has the same source definitions."""
from pathlib import Path
from sys import argv
root = Path(__file__).resolve().parents[1]
shared = (root / "OrdinaryDesigns/Shared.lean").read_text()
main = (root / "OrdinaryDesigns/Main.lean").read_text()
expected = shared.replace("module\n","module\n\npublic import Mathlib.Basic.Real.Basic\n",1)
expected += "\n" + main[main.index("namespace Designs"):]
expected += """
namespace Designs

/-- Theorem 1 conditional on Lemma 2. Only the comparison statement has a hole. -/
theorem theoremOne : Prescribing → Ordinary := by
  sorry

end Designs
"""
path = root / "Challenge.lean"
if argv[1:] == ["--write"]:
    path.write_text(expected)
if path.read_text() != expected:
    raise SystemExit("Statement changed. Inspect the diff and regenerate the challenge.")
