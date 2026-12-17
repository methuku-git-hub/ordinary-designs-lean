module

public import OrdinaryDesigns.Sources
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}


variable {ι : Type} [Fintype ι] {U : ι → Family n t} {π : ι → ℝ} {Y L : ℕ}

def star (t : ℕ) (e : Face n (t-1)) := (univ : Family n t).filter fun f => e.val ⊆ f.val

def tests (n t L : ℕ) :=
  (univ : Family n (t-1)).biUnion fun e =>
    (star t e).powerset.filter fun R => n < L*R.card

theorem tests_card (ht : 1 ≤ t) : (tests n t L).card ≤ 2^(n+n) := by
  have cnt (e : Face n (t-1)) (_ : e ∈ univ) :
      ((star t e).powerset.filter fun R => n < L*R.card).card ≤ 2^n := by
    apply (card_filter_le _ _).trans
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    change degree (univ : Family n t) e.val ≤ _
    rw [full_degree e (Nat.sub_le _ _),show t-(t-1) = 1 by omega,Nat.choose_one_right]
    exact Nat.sub_le _ _
  apply card_biUnion_le.trans
  apply (sum_le_sum cnt).trans
  rw [sum_const,Nat.nsmul_eq_mul,pow_add]
  apply Nat.mul_le_mul_right
  have sub : (univ : Family n (t-1)).card ≤ ((univ : Finset (Fin n)).powerset).card :=
    card_le_card_of_injOn Subtype.val (fun _ _ => mem_powerset.mpr (subset_univ _))
      (fun _ _ _ _ eq => Subtype.ext eq)
  simpa only [card_powerset,card_univ,Fintype.card_fin] using sub

theorem witness (W : Family n t) (bad : ¬L*delta (t-1) W ≤ n) :
    ∃ R ∈ tests n t L, R ⊆ W := by
  have ex : ∃ e : Face n (t-1), n < L*degree W e.val := by
    by_contra! h
    apply bad
    unfold delta
    by_cases lp : L = 0
    · simp [lp]
    have pos := Nat.pos_of_ne_zero lp
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le pos]
    apply Finset.sup_le
    intro e _
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact h _
  obtain ⟨e,high⟩ := ex
  let R := W.filter fun f => e.val ⊆ f.val
  have sub : R ⊆ star t e := fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  exact ⟨R,mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr sub,high⟩⟩,
    filter_subset _ _⟩

theorem bad_mass (ht : 1 ≤ t) (hn : 1 ≤ n) (hy : 1 ≤ Y) (pos : ∀ i, 0 ≤ π i)
    (surv : Survival (2^(3*L)*Y) U π) :
    2 * (∑ i with ¬ L * delta (t-1) (U i) ≤ n, π i) ≤ 1 := by
  let f := fun R : Family n t => ∑ i with R ⊆ U i, π i
  let D := tests n t L
  have bound (R) (hr : R ∈ D) : ((2^(3*n) : ℕ) : ℝ) * f R ≤ 1 := by
    obtain ⟨e,_,hh⟩ := mem_biUnion.mp hr
    have large := (mem_filter.mp hh).2
    have le : 2^(3*n) ≤ (2^(3*L)*Y)^R.card := by
      apply le_trans _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hy) _)
      rw [← pow_mul,Nat.mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ large.le)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (sum_nonneg fun i _ => pos i)).trans (surv R)
  have cnt := sum_le_sum bound
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at cnt
  have cover : (∑ i with ¬ L * delta (t-1) (U i) ≤ n, π i) ≤ ∑ R ∈ D, f R := by
    unfold f
    simp only [sum_filter]
    rw [sum_comm (s := D)]
    apply sum_le_sum
    intro i _
    by_cases h : L * delta (t-1) (U i) ≤ n
    · rw [ite_eq_right (not_not.mpr h)]
      exact sum_nonneg fun _ _ => by split; exact pos _; exact le_rfl
    obtain ⟨R,hr,sub⟩ := witness _ h
    apply le_trans _ (single_le_sum (f := fun R => if R ⊆ U i then π i else 0)
      (fun _ _ => by split; exact pos _; exact le_rfl) hr)
    simp [h,sub]
  have size : 2*D.card ≤ 2^(3*n) := by
    apply (Nat.mul_le_mul_left _ (tests_card ht)).trans
    rw [Nat.mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have positive : (0 : ℝ) < ((2^(3*n) : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ positive).mp
  rw [mul_one,mul_left_comm]
  have le := (mul_le_mul_of_nonneg_left cover positive.le).trans cnt
  apply (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans
  exact_mod_cast size

end
end Designs.Extension
