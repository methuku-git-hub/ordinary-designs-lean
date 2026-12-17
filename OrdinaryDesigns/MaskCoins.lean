module

public import OrdinaryDesigns.MaskDie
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

def point : Die Unit where
  mass _ := 1
  positive _ := zero_le_one
  norm := by simp

def coin (p : ℝ) (hp : 0 ≤ p) (hl : p ≤ 1) : Die Bool where
  mass i := if i then p else 1-p
  positive i := by cases i <;> simp [hp,hl]
  norm := by simp

theorem coin_yes (hp : 0 ≤ p) (hl : p ≤ 1) :
    (coin p hp hl).prob (· = true) = p := by
  simp [Die.prob,Die.avg,coin,Draw.bit]

variable [Fintype α] [Fintype β] (D : Die α) (E : Die β)

def Die.prod (D : Die α) (E : Die β) : Die (α × β) where
  mass i := D.mass i.1 * E.mass i.2
  positive i := mul_nonneg (D.positive _) (E.positive _)
  norm := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,E.norm,mul_one,D.norm]

theorem Die.fubini (f : α × β → ℝ) :
    (D.prod E).avg f = D.avg fun i => E.avg fun j => f (i,j) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [prod,mul_assoc,mul_sum]

theorem Die.left (f : α → ℝ) : (D.prod E).avg (fun i => f i.1) = D.avg f := by
  rw [fubini]
  simp_rw [const]

theorem Die.right (g : β → ℝ) : (D.prod E).avg (fun i => g i.2) = E.avg g := by
  rw [fubini]
  exact D.const (E.avg g)

theorem Die.both (P : α → Prop) (Q : β → Prop) :
    (D.prod E).prob (fun i => P i.1 ∧ Q i.2) = D.prob P * E.prob Q := by
  unfold prob
  rw [fubini,mul_comm,← D.mul]
  apply D.congr
  intro i
  by_cases p : P i
  · simp [p,Draw.bit]
  simp [p,Draw.bit,const]

theorem Die.compl (P : α → Prop) :
    D.prob (fun i => ¬P i) = 1-D.prob P := by
  unfold prob
  rw [← D.const 1,← D.sub]
  exact D.congr fun i => by by_cases p : P i <;> simp [p,Draw.bit]

theorem Die.first (P : α → Prop) : (D.prod E).prob (fun i => P i.1) = D.prob P :=
  D.left E (fun i => bit (P i))

theorem Die.second (P : β → Prop) : (D.prod E).prob (fun i => P i.2) = E.prob P :=
  D.right E (fun i => bit (P i))

theorem Die.constant_and (P : α → Prop) (Q : Prop) :
    D.prob (fun i => Q ∧ P i) = bit Q * D.prob P := by
  by_cases m : Q
  · simp [m,Draw.bit]
  rw [D.never (fun i a => m a.1),bit_no m,zero_mul]

end
end Designs.Masks
