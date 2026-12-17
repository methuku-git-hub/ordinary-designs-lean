module

public import OrdinaryDesigns.MaskBucket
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

open Words Residual Trials Sampling
variable [Fintype ι] {mask : ι → γ → Family n t} {σ μ : ℝ} {M d₀ : ℕ}

variable [Fintype α] {D : Die α}

theorem Die.majority (D : Die α) (P : ι → α → Prop)
    (le : ∀ j, D.prob (fun i => ¬P j i) ≤ 1/4) :
    1/2 ≤ D.prob (fun i => Fintype.card ι ≤ 2*(univ.filter fun j => P j i).card) := by
  let N := Fintype.card ι
  let miss := fun i => (univ.filter fun j => ¬P j i).card
  let event := fun i => N ≤ 2*(univ.filter fun j => P j i).card
  have bound : D.avg (fun i => (miss i:ℝ)) ≤ (N:ℝ)/4 := by
    unfold miss
    rw [D.size]
    simp only [mem_filter,mem_univ,true_and]
    apply (sum_le_sum fun j _ => le j).trans_eq
    rw [sum_const,nsmul_eq_mul,card_univ]
    unfold N
    ring
  by_cases ne : N = 0
  · change 1/2 ≤ D.prob event
    rw [D.sure (P := event) (fun i => ne.trans_le (Nat.zero_le _))]
    norm_num
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne)
  have cost (i) : (N:ℝ)*bit (¬event i) ≤ 2*(miss i:ℝ) := by
    by_cases ok : event i
    · rw [bit_no (not_not_intro ok),mul_zero]
      positivity
    rw [bit_yes ok,mul_one]
    have q : (univ.filter fun j => P j i).card + miss i = N :=
      (card_filter_add_card_filter_not (s := univ) (fun j => P j i)).trans card_univ
    unfold event at ok
    exact_mod_cast (show N ≤ 2*miss i by omega)
  have pay := D.mono cost
  rw [D.mul,D.mul] at pay
  change (N:ℝ)*D.prob (fun i => ¬event i) ≤ _ at pay
  rw [D.compl] at pay
  change 1/2 ≤ D.prob event
  apply le_of_mul_le_mul_left _ np
  linarith only [pay,bound]

def restrict (D : Die α) (P : α → Prop) (i : α) :=
  D.mass i * bit (P i) / D.prob P

theorem restrict_sum (P : α → Prop) (hp : 1/2 ≤ D.prob P) :
    ∑ i, restrict D P i = 1 := by
  have pp : 0 < D.prob P := by linarith
  unfold restrict
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ pp.ne'

theorem restrict_test (P : α → Prop) (hp : 1/2 ≤ D.prob P)
    (Q : α → Prop) [DecidablePred Q] :
    ∑ i with Q i, restrict D P i ≤ 2*D.prob Q := by
  have pp : 0 < D.prob P := by linarith
  have bound : ∀ i, restrict D P i ≤ 2*D.mass i := by
    intro i
    rw [restrict,div_le_iff₀ pp]
    have v := mul_le_mul_of_nonneg_left hp (D.positive i)
    by_cases u : P i
    · rw [bit_yes u]
      linarith only [v]
    rw [bit_no u,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (D.positive i)) pp.le
  apply (sum_le_sum fun i _ => bound i).trans_eq
  rw [← mul_sum,Die.prob,Die.avg,sum_filter]
  congr 1
  exact sum_congr rfl fun i _ => by by_cases m : Q i <;> simp [Draw.bit,m]

end
end Designs.Masks
