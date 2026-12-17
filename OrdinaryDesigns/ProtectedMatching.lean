module

public import OrdinaryDesigns.ProtectedLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section

variable {n k t d r K Y D κ M : ℕ} {G R : Family n t}

theorem discount {s v u : ℕ} (p : 0 < s) (large : 2*v ≤ 3*u) :
    2^s*v ≤ 3^s*u := by
  cases s with
  | zero => omega
  | succ s =>
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) s) large

theorem mix {S : Finset (Family n t)} {ι : S → Type} [∀ i, Fintype (ι i)]
    {U : ∀ i, ι i → Family n t} {π : ∀ i, ι i → ℝ}
    (hy : 1 ≤ Y) (small : 3*Y*r ≤ G.card) (sub : S ⊆ G.powersetCard r)
    (large : 2*(G.powersetCard r).card ≤ 3*S.card) (ne : S.Nonempty)
    (norm : ∀ i, ∑ j, π i j = 1)
    (surv : ∀ i, Survival (3*Y) (U i) (π i)) :
    Survival Y (left U) (wt π) := by
  intro R
  by_cases e : R = ∅
  · simp [e,wt_total ne norm]
  have cost := test (by omega) small sub surv R
  have p : 0 < ((3^R.card:ℕ):ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ p).mp
  rw [← mul_assoc,← Nat.cast_mul,← mul_pow,mul_one]
  apply cost.trans
  rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne)),← Nat.cast_mul]
  exact Nat.cast_le.mpr (discount (card_pos.mpr (nonempty_iff_ne_empty.mpr e)) large)

variable {A : Family n 1} {F X : Family n (d+1)}

/-- Protect some points before applying the general survival theorem.
A successful proportion of two thirds suffices for all joint tests. -/
theorem matching (hy : 1 ≤ Y) (small : 3*Y*r ≤ A.card) (enough : n ≤ 4*Y*r)
    {S : Finset (Family n 1)} (sub : S ⊆ A.powersetCard r)
    (large : 2*(A.powersetCard r).card ≤ 3*S.card)
    (h : ∀ i : S, Leftovers (3*Y) (A \ i.val) F X) :
    MatchingData Y 1 (loadOf A) F X := by
  have ne : S.Nonempty := by
    have p : 0 < (A.powersetCard r).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3*Y)).trans small)
    exact card_pos.mp (by omega)
  choose ι inst U π pos norm surv stage using h
  let : ∀ i, Fintype (ι i) := inst
  refine ⟨Σ i, ι i,inferInstance,left U,wt π,
    fun z => div_nonneg (pos z.1 z.2) (Nat.cast_nonneg _),wt_total ne norm,
    fun R _ => mix hy small sub large ne norm surv R,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨ia,ic⟩ := mem_powersetCard.mp (sub i.property)
  obtain ⟨inc,done⟩ := stage i j
  constructor
  · apply enough.trans
    apply Nat.mul_le_mul_left
    exact ic.ge.trans (card_le_card (show i.val ⊆ left U ⟨i,j⟩ from subset_union_left))
  have p := Partial.keep (show Disjoint (A \ i.val) i.val from sdiff_disjoint) inc done
  rwa [union_sdiff_of_subset ia] at p

end
end Designs.Protect
