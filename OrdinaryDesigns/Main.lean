module

public import OrdinaryDesigns.Shared
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Designs
noncomputable section

variable {n k h : ℕ}

def HasDesign (t v : ℕ) (G : Family n k) : Prop :=
  ∃ D ⊆ G, IsDesign t v D

def SigmaTime (t v : ℕ) (w : History n k) (j : ℕ) : Prop :=
  First w (HasDesign t v) j

/-- Equality at a common finite rank, simultaneously for all admissible indices. -/
def Hits (t h : ℕ) (w : History n k) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∃ j, SigmaTime t v w j ∧ Tau t v w j

/-- Theorem 1. The same good orderings work for every schedule. For each
fixed forbidden family the rules are chosen independently of the requested
error bound, before the ordering is sampled. -/
def Ordinary : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u →
      ∃ n₀ : ℕ, k ≤ n₀ ∧ ∀ n ≥ n₀, ∀ F : Family n k,
        (delta t F : ℝ) ≤ η * B n k t →
        Except u F fun w =>
          Hits t h w ∧ ∀ a : Schedule h, Valid n k t a →
            Success t a (fun _ _ => True) (Φ n F a) w

end
end Designs
