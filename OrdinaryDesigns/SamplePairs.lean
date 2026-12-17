module

public import OrdinaryDesigns.TotalDeletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

theorem joint_cost (ht : t < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Family n k) (p : ℝ),
      0 ≤ p → p*B n k t ≤ log n → ∀ e f : Face n t, e ≠ f →
        ((Draw.joint K e f).card*p)^2 * n ≤ 1 := by
  have l : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have z := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
    ((2*(Designs.d k t:ℝ))^2)
  rw [mul_zero] at z
  filter_upwards [eventually_ge_atTop (2*k),z.eventually (ge_mem_nhds zero_lt_one)] with n hn l
  intro K p hp size e f ne
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  change (2*(Designs.d k t:ℝ))^2*(log n ^2/n) ≤ 1 at l
  rw [← mul_div_assoc,div_le_iff₀ pn,one_mul,← mul_pow] at l
  have b : n*(Draw.joint K e f).card ≤ 2*(B n k t*Designs.d k t) := by
    have eq : (Draw.joint K e f).card = overlap K e f := by
      simp only [Draw.joint,Draw.star,filter_filter,overlap]
    rw [eq]
    apply (Nat.mul_le_mul_right _ (show n ≤ 2*(n-t) by omega)).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (overlap_bound _ ne ht (by omega))
  have v : (n:ℝ)*(Draw.joint K e f).card ≤ 2*(B n k t*(Designs.d k t:ℝ)) := by
    exact_mod_cast b
  have s : (n:ℝ)*((Draw.joint K e f).card*p) ≤ 2*Designs.d k t*log n := by
    linarith [mul_le_mul_of_nonneg_right v hp,
      mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (Designs.d k t) : (0:ℝ) ≤ _)]
  apply (mul_le_mul_iff_right₀ pn).mp
  linarith [(pow_le_pow_left₀ (by positivity) s 2).trans l]

theorem pair_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (e f : Face n t) (m : ℕ) :
    pr K p (fun Q => m < (Draw.joint Q e f).card) ≤
      ((Draw.joint K e f).card*p)^m := by
  let R := Draw.joint K e f
  apply le_trans (union_bound hp hp' (R.powersetCard m)
    (fun H Q => H ⊆ Q) ?_ (d := p^m) ?_)
  · rw [card_powersetCard,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow R.card m) (by positivity)
  · intro Q h b
    obtain ⟨H,j,u⟩ := exists_subset_card_eq b.le
    exact ⟨H,mem_powersetCard.mpr
      ⟨j.trans (filter_subset_filter _ (filter_subset_filter _ h)),u⟩,
      j.trans ((filter_subset _ _).trans (filter_subset _ _))⟩
  intro H h
  obtain ⟨s,eq⟩ := mem_powersetCard.mp h
  rw [Lopsided.specified p (s.trans ((filter_subset _ _).trans (filter_subset _ _))),eq]

theorem pair_sample (ht : t < k) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Family n k) (p : ℝ),
      0 ≤ p → p ≤ 1 → p*B n k t ≤ log n →
      pr K p (fun Q => ¬Draw.Codegrees (2*(q+t+t)) t Q) ≤ ((n:ℝ)^q)⁻¹ := by
  filter_upwards [joint_cost ht,eventually_ge_atTop 1] with n small hn
  intro K p hp hp' size
  let m := q+t+t
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let F (e f : Face n t) (Q : Family n k) := e ≠ f ∧ 2*m < (Draw.joint Q e f).card
  have cost (e f : Face n t) : pr K p (F e f) ≤ ((n:ℝ)^m)⁻¹ := by
    by_cases ne : e = f
    · simp [F,ne]
    apply (pr_mono hp hp' fun _ _ u => u.2).trans
      ((pair_bound hp hp' e f (2*m)).trans ?_)
    apply (mul_le_mul_iff_left₀ (pow_pos pn m)).mp
    rw [pow_mul,← mul_pow,inv_mul_cancel₀ (by positivity)]
    exact pow_le_one₀ (by positivity) (small K p hp size e f ne)
  have val : (n:ℝ)^t*(n^t*((n:ℝ)^m)⁻¹) = ((n:ℝ)^q)⁻¹ := by
    unfold m
    rw [pow_add,pow_add]
    field_simp
  rw [← val]
  apply root_bound hp hp' (fun e Q => ∃ f, F e f Q) _ _ (by positivity)
  · intro Q _ h
    unfold Draw.Codegrees at h
    push Not at h
    exact h
  intro e
  exact root_bound hp hp' (F e) (fun _ _ h => h) (cost e) (by positivity)

end
end Designs.Trimming
