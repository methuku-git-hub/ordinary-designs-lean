module

public import OrdinaryDesigns.MaskIsolation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

def through (K : Family n k) (e : Face n t) := K.filter fun B => e ∈ trace t B

theorem through_iff : B ∈ through K e ↔ B ∈ K ∧ e ∈ trace t B := mem_filter

/-- Fractional coverage with a bound on the weight of any block. -/
structure Weights (A : Family n t) (F K : Family n k) (w : Face n k → ℝ) (C : ℝ) : Prop where
  good : K ⊆ legal A F
  pos : ∀ B, 0 ≤ w B
  cap : ∀ B, w B * (n:ℝ)^(k-t) ≤ C
  rows : ∀ e ∈ A, ∑ B ∈ through K e, w B = 1

def PairBound (t : ℕ) (K : Family n k) (w : Face n k → ℝ) (δ : ℝ) :=
  ∀ e u : Face n t, e ≠ u → ∑ B ∈ through K e with u ∈ trace t B, w B ≤ δ

theorem Weights.inside (h : Weights A F K w C) (m : B ∈ K) : trace t B ⊆ A :=
  fun _ v => (mem_filter.mp (h.good m)).2.2 _ (in_trace.mp v)

theorem Weights.pairs (h : Weights A F K w C) (ht : t < k)
    (hn : 2*k ≤ n) (cp : 0 < C) (le : 2*(k-t:ℕ)*C ≤ δ*(n:ℝ)) :
    PairBound t K w δ := by
  intro e u ne
  let R := (through K e).filter fun B => u ∈ trace t B
  have v : R.card = overlap K e u := by simp only [R,through,filter_filter,in_trace,overlap]
  have size : n*R.card ≤ 2*(n^(k-t)*(k-t)) := by
    rw [v]
    apply (Nat.mul_le_mul_right _ (show n ≤ 2*(n-t) by omega)).trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact (overlap_bound K ne ht (by omega)).trans
      (Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (Nat.sub_le n t) _)))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have sc : (n:ℝ)*R.card ≤ 2*((n:ℝ)^(k-t)*((k-t:ℕ):ℝ)) := by exact_mod_cast size
  have total : (∑ B ∈ R, w B)*(n:ℝ)^(k-t) ≤ R.card*C := by
    rw [sum_mul]
    exact (sum_le_sum fun B _ => h.cap B).trans_eq (by rw [sum_const,nsmul_eq_mul])
  apply le_of_mul_le_mul_right _ (pow_pos np (k-t))
  apply total.trans
  apply le_of_mul_le_mul_left _ np
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right sc cp.le).trans ?_
  convert mul_le_mul_of_nonneg_right le (pow_pos np (k-t)).le using 1 <;> ring

theorem PairBound.many (h : PairBound t K w δ) (pos : ∀ B, 0 ≤ w B)
    (no : e ∉ S) :
    ∑ B ∈ through K e with ¬Disjoint S (trace t B), w B ≤ S.card*δ := by
  have fold : ∀ B, w B * bit (¬Disjoint S (trace t B)) ≤
      ∑ u ∈ S, w B * bit (u ∈ trace t B) := by
    intro B
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bit_exists (fun m => not_disjoint_iff.mp m)) (pos B)
  have c := sum_le_sum (s := through K e) fun B _ => fold B
  rw [sum_comm (s := through K e) (t := S)] at c
  have l (u) (m : u ∈ S) : (∑ B ∈ through K e with u ∈ trace t B, w B) ≤ δ :=
    h e u (by rintro rfl; contradiction)
  have bound := sum_le_sum l
  rw [sum_const,nsmul_eq_mul] at bound
  simp only [Draw.bit,mul_ite,mul_one,mul_zero,← sum_filter] at c
  exact c.trans bound

end
end Designs.Masks
