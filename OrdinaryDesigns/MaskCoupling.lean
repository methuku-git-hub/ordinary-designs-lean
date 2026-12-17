module

public import OrdinaryDesigns.MaskCoins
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

theorem indicators (I : Finset ι) (q : ι → ℝ) (pos : ∀ j, 0 ≤ q j)
    (le : ∀ j, q j ≤ 1) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (P : ι → α → Prop),
      ∀ j ∈ I, D.prob (P j) = q j := by
  induction I using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, point, fun _ _ => False, by simp⟩
  | @insert i I m ih =>
    obtain ⟨α,inst,D,P,h⟩ := ih
    let E := coin (q i) (pos i) (le i)
    refine ⟨α × Bool, inferInstance, D.prod E,
      fun j x => if j = i then x.2 = true else P j x.1, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|jI
    · simp only [ite_true]
      exact (D.second E (· = true)).trans (coin_yes (pos j) (le j))
    have ne : j ≠ i := by rintro rfl; contradiction
    simp only [ite_eq_right ne]
    exact (D.first E (P j)).trans (h j jI)

/-- A single common decision dominates every named trial. The named
trials need no independence from one another. -/
theorem shared_coin [Fintype ι] (p : ℝ) (hp : 0 < p) (hl : p ≤ 1)
    (q : ι → ℝ) (pos : ∀ j, 0 ≤ q j) (le : ∀ j, q j ≤ p) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (R : α → Prop) (Y : ι → α → Prop),
      D.prob R = p ∧ (∀ j x, Y j x → R x) ∧ ∀ j, D.prob (Y j) = q j := by
  obtain ⟨α,inst,D,P,h⟩ := indicators univ (fun j => q j/p)
    (fun j => div_nonneg (pos _) hp.le) (fun j => (div_le_one hp).mpr (le j))
  let E := coin p hp.le hl
  refine ⟨Bool × α,inferInstance,E.prod D,fun x => x.1 = true,
    fun j x => x.1 = true ∧ P j x.2, (E.first D (· = true)).trans (coin_yes _ _),
    fun _ _ h => h.1,?_⟩
  intro j
  rw [E.both D (· = true) (P j),h j (mem_univ _)]
  exact (congrArg (· * (q j / p)) (coin_yes hp.le hl)).trans (mul_div_cancel₀ _ hp.ne')

theorem exponential_coin [Fintype ι] (hp : 0 < p) (hl : p ≤ 1)
    (w : ι → ℝ) (pos : ∀ j, 0 ≤ a * w j) (le : ∀ j, a * w j ≤ p) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (R : α → Prop) (Y : ι → α → Prop),
      D.prob R = p ∧ (∀ j x, Y j x → R x) ∧
      ∀ j, D.prob (fun x => ¬Y j x) = exp (-(a * w j)) := by
  obtain ⟨α,inst,D,R,Y,r,m,f⟩ := shared_coin p hp hl (fun j => 1-exp (-(a*w j)))
    (fun j => sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (pos j))))
    (fun j => by linarith [le j,add_one_le_exp (-(a*w j))])
  exact ⟨α,inst,D,R,Y,r,m,fun j => by rw [D.compl, f j, sub_sub_cancel]⟩

end
end Designs.Masks
