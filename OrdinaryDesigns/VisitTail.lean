module

public import OrdinaryDesigns.Crossings
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

variable {H E : ℕ}

theorem visits_tail (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m)
    (small : L*m*delta (t-1) V ≤ n) (disj : Disjoint V W) (few : W.card ≤ E*m)
    (hr : r ≤ m) (size : n ≤ 2^(κ*m))
    (lp : 0 < L) (large : exp (tilt κ M H) * b k t * coefficient k E ≤ (L:ℝ)) :
    n^M * (univ.filter fun y : Lists n k t r =>
      ¬H*visits (cross k V W) y ≤ (m:ℝ)).card ≤ Fintype.card (Lists n k t r) := by
  let P := cross k V W
  let a := tilt κ M H
  let D := univ.filter fun y : Lists n k t r => ¬H*visits P y ≤ (m:ℝ)
  have one (y) (hy : y ∈ D) : ((n^M:ℕ):ℝ)*exp m ≤ exp (a*visits P y) := by
    have z := (lt_of_not_ge (mem_filter.mp hy).2).le
    have p := log_input (show 0 < n by omega) size
    rw [power_exact _ (show 0 < n by omega),← exp_add]
    apply exp_le_exp.mpr
    unfold a tilt
    linarith only [mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ (κ:ℝ)*M+1 by positivity),
      mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) M)]
  have bound := (sum_le_sum one).trans (sum_le_univ_sum_of_nonneg
    (fun y => (exp_pos (a*visits P y)).le))
  have cost := cross_cost hk hn mp small disj few hr a lp large
  have h := (bound.trans (visits_moment hk.le (by omega) P a r)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cost) (Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (D.card:ℝ),← Nat.cast_mul] at h
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (exp_pos _)).mp h)

def Limit (H m : ℕ) (V : Family n t) (W : Face n t → Family n t)
    (y : Lists n k t r) := ∀ v, H*visits (cross k V (W v)) y ≤ (m:ℝ)

theorem all_visits (hk : t < k) (hn : 2*k ≤ n) (mp : 0 < m)
    (small : L*m*delta (t-1) V ≤ n) (W : Face n t → Family n t)
    (disj : ∀ v, Disjoint V (W v)) (few : ∀ v, (W v).card ≤ E*m)
    (hr : r ≤ m) (size : n ≤ 2^(κ*m))
    (lp : 0 < L) (large : exp (tilt κ (M+t) H) * b k t * coefficient k E ≤ (L:ℝ)) :
    n^M * (univ.filter fun y : Lists n k t r => ¬ Limit H m V W y).card ≤
      Fintype.card (Lists n k t r) := by
  let D (v : Face n t) := univ.filter fun y : Lists n k t r =>
    ¬H*visits (cross k V (W v)) y ≤ (m:ℝ)
  have each (v) (_ : v ∈ univ) : n^(M+t)*(D v).card ≤ Fintype.card (Lists n k t r) :=
    visits_tail hk hn mp small (disj v) (few v) hr size lp large
  have cnt := sum_le_sum each
  rw [← mul_sum,sum_const,Nat.nsmul_eq_mul,card_univ,face_count] at cnt
  let bad := univ.filter fun y : Lists n k t r => ¬ Limit H m V W y
  have sub : bad ⊆ univ.biUnion D := by
    intro y hy
    obtain ⟨v,hv⟩ := not_forall.mp (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) (by omega : 0 < n))
  rw [← Nat.mul_assoc,Nat.mul_comm (n^t),← pow_add]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  exact cnt.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

end
end Designs.Repair
