module

public import OrdinaryDesigns.MaskSpread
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

def trace (t : ℕ) (T : Face n k) := tile t T.val

@[simp] theorem in_trace : e ∈ trace t T ↔ e.val ⊆ T.val := by simp [trace,tile]

theorem trace_size (t : ℕ) (T : Face n k) : (trace t T).card = k.choose t := by
  rw [trace,tile_size,T.property]

def around (k : ℕ) (e : Face n t) := (univ : Family n k).filter fun T => e.val ⊆ T.val

@[simp] theorem in_around : T ∈ around k e ↔ e.val ⊆ T.val := by simp [around]

theorem around_limit (ht : t ≤ k) (e : Face n t) : (around k e).card ≤ n^(k-t) := by
  change degree (univ : Family n k) e.val ≤ _
  rw [full_degree e ht]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)

def conflicts (t : ℕ) (T : Face n k) :=
  ((trace t T).biUnion (around k)).erase T

theorem conflicts_limit (ht : t ≤ k) (T : Face n k) :
    (conflicts t T).card ≤ k.choose t * n^(k-t) := by
  apply (card_le_card (erase_subset _ _)).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun e _ => around_limit ht e).trans_eq
    (by rw [sum_const,Nat.nsmul_eq_mul,trace_size])

def alone (t : ℕ) (X : Family n k) := X.filter fun T => Disjoint (conflicts t T) X

theorem alone_packs (X : Family n k) (t : ℕ) : IsPacking t (alone t X) := by
  apply Finset.sup_le
  intro e _
  apply card_le_one.mpr
  intro B bg T tg
  obtain ⟨a,b⟩ := mem_filter.mp bg
  obtain ⟨c,d⟩ := mem_filter.mp tg
  by_contra ne
  have z : T ∈ conflicts t B := mem_erase.mpr ⟨Ne.symm ne,mem_biUnion.mpr
    ⟨e,in_trace.mpr b,in_around.mpr d⟩⟩
  exact disjoint_left.mp (mem_filter.mp a).2 z (mem_filter.mp c).1

variable [Fintype α] {D : Die α} {R : α → Family n k}

theorem Spread.loss (h : Spread D R p) (ht : t ≤ k) (T : Face n k) :
    D.prob (fun i => T ∈ R i \ alone t (R i)) ≤
      (k.choose t:ℝ) * (n:ℝ)^(k-t) * p^2 := by
  have cost : ∀ B ∈ conflicts t T, D.prob (fun i => T ∈ R i ∧ B ∈ R i) ≤ p^2 :=
    fun _ m => h.pair (Ne.symm (mem_erase.mp m).1)
  refine (D.cover (I := conflicts t T) (fun B i => T ∈ R i ∧ B ∈ R i) ?_).trans
    ((sum_le_sum cost).trans ?_)
  · intro i m
    obtain ⟨x,l⟩ := mem_sdiff.mp m
    have no : ¬Disjoint (conflicts t T) (R i) := fun y => l (mem_filter.mpr ⟨x,y⟩)
    obtain ⟨B,m,b⟩ := not_disjoint_iff.mp no
    exact ⟨B,m,x,b⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast conflicts_limit ht T) (sq_nonneg _)

theorem Spread.collisions (h : Spread D R p) (ht : t ≤ k) :
    D.avg (fun i => ((R i \ alone t (R i)).card:ℝ)) ≤
      (k.choose t:ℝ) * ((n:ℝ)^(k-t)*p)^2 * (n:ℝ)^t := by
  rw [D.size]
  apply (sum_le_sum (fun T _ => h.loss ht T)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,face_count,N]
  have le : (n.choose k:ℝ) ≤ (n:ℝ)^(k-t)*(n:ℝ)^t := by
    rw [← pow_add,Nat.sub_add_cancel ht]
    exact_mod_cast Nat.choose_le_pow _ _
  exact (mul_le_mul_of_nonneg_right le (by positivity :
    0 ≤ (k.choose t:ℝ)*(n:ℝ)^(k-t)*p^2)).trans_eq (by ring)

end
end Designs.Masks
