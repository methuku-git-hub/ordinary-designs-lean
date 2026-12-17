module

public import OrdinaryDesigns.MaskWeights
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

def liveWeight (w : Face n k → ℝ) (L : Family n t) (B : Face n k) :=
  w B * bit (trace t B ⊆ L)

def volume (K : Family n k) (w : Face n k → ℝ) (e : Face n t) (L : Family n t) :=
  ∑ B ∈ through K e, liveWeight w L B

def hit (K : Family n k) (S : Family n t) :=
  K.filter fun B => ¬Disjoint S (trace t B)

def rate (K : Family n k) (w : Face n k → ℝ) (S L : Family n t) :=
  ∑ B ∈ hit K S, liveWeight w L B

theorem live_bound (pos : ∀ B, 0 ≤ w B) (L : Family n t) (T : Face n k) :
    0 ≤ liveWeight w L T ∧ liveWeight w L T ≤ w T := by
  unfold liveWeight Draw.bit
  split <;> simp [pos]

theorem rate_nn (pos : ∀ B, 0 ≤ w B) (K : Family n k) (S L : Family n t) :
    0 ≤ rate K w S L :=
  sum_nonneg fun T _ => (live_bound pos L T).1

theorem volume_zero (m : e ∉ L) (K : Family n k) (w : Face n k → ℝ) :
    volume K w e L = 0 := by
  apply sum_eq_zero
  intro T t
  have v : ¬trace _ T ⊆ L := fun h => m (h (through_iff.mp t).2)
  rw [liveWeight,bit_no v,mul_zero]

theorem rate_insert (K : Family n k) (w : Face n k → ℝ) (e : Face n t) (S L : Family n t) :
    rate K w (insert e S) L +
      (∑ B ∈ through K e ∩ hit K S, liveWeight w L B) = volume K w e L + rate K w S L := by
  have u : hit K (insert e S) = through K e ∪ hit K S := by
    ext T
    simp only [hit,mem_filter,disjoint_insert_left,not_and_or,not_not,mem_union,through_iff]
    tauto
  unfold rate volume
  rw [u,sum_union_inter]

theorem PairBound.rate_error (h : PairBound t K w δ) (pos : ∀ B, 0 ≤ w B)
    (dp : 0 ≤ δ) (S L : Family n t) :
    |rate K w S L - ∑ e ∈ S, volume K w e L| ≤ (S.card:ℝ)^2*δ := by
  induction S using Finset.induction_on with
  | empty => simp [rate,hit]
  | @insert e S m ih =>
    let R := through K e ∩ hit K S
    have sub : R ⊆ (through K e).filter fun T => ¬Disjoint S (trace t T) :=
      fun _ a => mem_filter.mpr ⟨(mem_inter.mp a).1,(mem_filter.mp (mem_inter.mp a).2).2⟩
    have l : 0 ≤ ∑ B ∈ R, liveWeight w L B :=
      sum_nonneg fun B _ => (live_bound pos L B).1
    have u : (∑ B ∈ R, liveWeight w L B) ≤ S.card*δ :=
      (sum_le_sum (fun B _ => (live_bound pos L B).2)).trans
        ((sum_le_sum_of_subset_of_nonneg sub (fun B _ _ => pos B)).trans (h.many pos m))
    have eq := rate_insert K w e S L
    rw [sum_insert m,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one]
    have sl : (S.card:ℝ)*δ ≤ (S.card:ℝ)*δ+(S.card:ℝ)*δ+δ := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) dp]
    rw [abs_le] at ih ⊢
    dsimp [R] at l u
    constructor <;> linarith only [ih.1,ih.2,l,u,eq,sl]

end
end Designs.Masks
