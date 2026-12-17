module

public import OrdinaryDesigns.ProjectionLaw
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

/-- Finite random choices. We allow zero probability for an outcome so
that deterministic choices and coins with parameter zero use the same type. -/
structure Die (α : Type) [Fintype α] where
  mass : α → ℝ
  positive : ∀ i, 0 ≤ mass i
  norm : ∑ i, mass i = 1

variable [Fintype α] [Fintype β] (D : Die α)

def Die.avg (f : α → ℝ) := ∑ i, D.mass i * f i

def Die.prob (P : α → Prop) := D.avg fun i => bit (P i)

theorem Die.const (c : ℝ) : D.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,D.norm,one_mul]

theorem Die.mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : D.avg f ≤ D.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (D.positive i)

theorem Die.congr {f g : α → ℝ} (h : ∀ i, f i = g i) : D.avg f = D.avg g :=
  congrArg D.avg (funext h)

theorem Die.nn {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ D.avg f :=
  (D.const 0).symm.le.trans (D.mono h)

theorem Die.le {f : α → ℝ} (h : ∀ i, f i ≤ c) : D.avg f ≤ c :=
  (D.mono h).trans_eq (D.const c)

theorem Die.add (f g : α → ℝ) :
    D.avg (fun i => f i + g i) = D.avg f + D.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem Die.sub (f g : α → ℝ) :
    D.avg (fun i => f i - g i) = D.avg f - D.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem Die.mul (c : ℝ) (f : α → ℝ) :
    D.avg (fun i => c * f i) = c * D.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Die.sum (S : Finset ι) (f : ι → α → ℝ) :
    D.avg (fun i => ∑ j ∈ S, f j i) = ∑ j ∈ S, D.avg (f j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem Die.abs_le (f : α → ℝ) : |D.avg f| ≤ D.avg (fun i => |f i|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (D.positive i)]

theorem Die.pos (P : α → Prop) : 0 ≤ D.prob P := D.nn fun _ => bit_pos _

theorem Die.prop {P Q : α → Prop} (h : ∀ i, P i → Q i) : D.prob P ≤ D.prob Q :=
  D.mono fun i => bit_mono (h i)

theorem Die.sure {P : α → Prop} (h : ∀ i, P i) : D.prob P = 1 := by
  unfold prob
  exact (D.congr (g := fun _ => 1) fun i => bit_yes (h i)).trans (D.const 1)

theorem Die.never {P : α → Prop} (h : ∀ i, ¬P i) : D.prob P = 0 := by
  unfold prob
  exact (D.congr (g := fun _ => 0) fun i => bit_no (h i)).trans (D.const 0)

theorem Die.upper (P : α → Prop) : D.prob P ≤ 1 :=
  (D.prop (Q := fun _ => True) (fun _ _ => trivial)).trans_eq (D.sure fun _ => trivial)

theorem Die.same {P Q : α → Prop} (e : ∀ i, P i ↔ Q i) : D.prob P = D.prob Q :=
  congrArg D.prob (funext fun i => propext (e i))

theorem Die.cover {I : Finset ι} {P : α → Prop} (Q : ι → α → Prop)
    (h : ∀ i, P i → ∃ j ∈ I, Q j i) : D.prob P ≤ ∑ j ∈ I, D.prob (Q j) :=
  (D.mono (fun i => bit_exists (h i))).trans_eq (D.sum I (fun j i => bit (Q j i)))

end
end Designs.Masks
