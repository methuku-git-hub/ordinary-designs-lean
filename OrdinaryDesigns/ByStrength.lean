module

public import OrdinaryDesigns.Main

@[expose] public section
namespace Designs
open Finset
noncomputable section

/-! The assertions of Lemma 2 and Theorem 1 with k and t fixed.
The general assertions are definitionally their universal closures. -/

def PrescribingAt (k t : ℕ) : Prop :=
  ∀ h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∀ P : Stage a → Set (Family n k), (∀ i, PackingHyp t J K (P i)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => ContainsPacking (P i)) Φ)

def OrdinaryAt (k t : ℕ) : Prop :=
  ∀ h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u →
      ∃ n₀ : ℕ, k ≤ n₀ ∧ ∀ n ≥ n₀, ∀ F : Family n k,
        (delta t F : ℝ) ≤ η * B n k t →
        Except u F fun w =>
          Hits t h w ∧ ∀ a : Schedule h, Valid n k t a →
            Success t a (fun _ _ => True) (Φ n F a) w

theorem prescribing_iff : Prescribing ↔ ∀ k t, PrescribingAt k t := Iff.rfl
theorem ordinary_iff : Ordinary ↔ ∀ k t, OrdinaryAt k t := Iff.rfl

end
end Designs
