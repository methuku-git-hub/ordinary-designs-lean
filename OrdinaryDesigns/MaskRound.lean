module

public import OrdinaryDesigns.MaskInsert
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

variable [Fintype ι]

/-- The same raw sample works for every index. An index may see only
some of the sample. Within each index the void probabilities factor. -/
theorem sample_round [DecidableEq γ] (V : Finset γ) (w : ι → γ → ℝ)
    (hp : 0 < p) (hl : p ≤ 1) (lo : ∀ j z, 0 ≤ a*w j z) (hi : ∀ j z, a*w j z ≤ p) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (X : α → Finset γ) (Y : ι → α → Finset γ),
      (∀ i, X i ⊆ V) ∧ (∀ j i, Y j i ⊆ X i) ∧
      (∀ U ⊆ V, D.prob (fun i => U ⊆ X i) = p^U.card) ∧
      ∀ j, ∀ U ⊆ V, D.prob (fun i => Disjoint U (Y j i)) = exp (-(a*∑ z ∈ U, w j z)) := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,point,fun _ => ∅,fun _ _ => ∅,fun _ => Subset.refl _,fun _ _ => Subset.refl _,
      fun U h => ?_,fun j U h => ?_⟩
    · rw [subset_empty.mp h,card_empty,pow_zero]
      exact point.sure fun _ => empty_subset _
    rw [subset_empty.mp h,sum_empty,mul_zero,neg_zero,exp_zero]
    exact point.sure fun _ => by simp
  | @insert z V m ih =>
    obtain ⟨α,inst,D,X,Y,sub,incl,test,miss⟩ := ih
    obtain ⟨β,binst,E,R,P,pr,g,o⟩ :=
      exponential_coin (a := a) hp hl (fun j => w j z) (fun j => lo j z) (fun j => hi j z)
    refine ⟨α × β,inferInstance,D.prod E,extend z X R,fun j => extend z (Y j) (P j),
      extend_sub sub R,fun j => extend_mono (incl j) (g j),
      fun U l => extend_has m sub R pr test l,?_⟩
    exact fun j U l => extend_miss m (fun i => (incl j i).trans (sub i)) (P j) (o j) (miss j) l

def Spread [Fintype α] (D : Die α) (X : α → Finset γ) (p : ℝ) :=
  ∀ U, D.prob (fun i => U ⊆ X i) ≤ p^U.card

def Avoids [Fintype α] (D : Die α) (Y : α → Finset γ) (w : γ → ℝ) (a : ℝ) :=
  ∀ U : Finset γ, D.prob (fun i => Disjoint U (Y i)) = exp (-(a*∑ z ∈ U, w z))

theorem common_round [Fintype γ] (w : ι → γ → ℝ)
    (hp : 0 < p) (hl : p ≤ 1) (lo : ∀ j z, 0 ≤ a*w j z) (hi : ∀ j z, a*w j z ≤ p) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (X : α → Finset γ) (Y : ι → α → Finset γ),
      Spread D X p ∧ ∀ j, (∀ i, Y j i ⊆ X i) ∧ Avoids D (Y j) (w j) a := by
  obtain ⟨α,inst,D,X,Y,_,incl,test,miss⟩ := sample_round univ w hp hl lo hi
  exact ⟨α,inst,D,X,Y,fun U => (test U (subset_univ _)).le,
    fun j => ⟨incl j,fun U => miss j U (subset_univ _)⟩⟩

end
end Designs.Masks
