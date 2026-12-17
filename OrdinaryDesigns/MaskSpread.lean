module

public import OrdinaryDesigns.MaskRound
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

variable [Fintype α] [Fintype β] {D : Die α} {E : Die β}
  {U : α → Finset γ} {V : β → Finset γ}

theorem Spread.sub (h : Spread D U p) {W : α → Finset γ} (s : ∀ i, W i ⊆ U i) :
    Spread D W p :=
  fun T => (D.prop (fun i x => Subset.trans x (s i))).trans (h T)

theorem Spread.combine [DecidableEq γ] (h : Spread D U c) (g : Spread E V p)
    (hp : 0 ≤ p) (l : p ≤ c) :
    Spread (D.prod E) (fun i => U i.1 ∪ V i.2) (2*c) := by
  intro T
  let f := fun S : Finset γ => fun i : α × β => S ⊆ U i.1 ∧ T \ S ⊆ V i.2
  have bound : ∀ S ∈ T.powerset, (D.prod E).prob (f S) ≤ c^T.card := by
    intro S m
    unfold f
    rw [D.both E (fun i => S ⊆ U i) (fun i => T \ S ⊆ V i)]
    have hc := hp.trans l
    refine (mul_le_mul (h S) ((g _).trans (pow_le_pow_left₀ hp l _))
      (E.pos _) (pow_nonneg hc _)).trans_eq ?_
    rw [← pow_add,card_sdiff_of_subset (mem_powerset.mp m),
      Nat.add_sub_of_le (card_le_card (mem_powerset.mp m))]
  apply le_trans _ ((sum_le_sum bound).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]))
  apply Die.cover _ f
  intro i m
  refine ⟨T ∩ U i.1,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
  intro x mx
  obtain ⟨t,y⟩ := mem_sdiff.mp mx
  exact (mem_union.mp (m t)).resolve_left (fun j => y (mem_inter.mpr ⟨t,j⟩))

theorem Spread.pair [DecidableEq γ] (h : Spread D U p) {x y : γ} (ne : x ≠ y) :
    D.prob (fun i => x ∈ U i ∧ y ∈ U i) ≤ p^2 := by
  simpa [ne,insert_subset_iff] using h {x,y}

theorem Die.size (D : Die α) (U : α → Finset γ) [Fintype γ] :
    D.avg (fun i => ((U i).card:ℝ)) = ∑ x, D.prob (fun i => x ∈ U i) := by
  refine Eq.trans ?_ (D.sum univ (fun x i => bit (x ∈ U i)))
  apply D.congr
  intro i
  have q : (univ.filter fun x => x ∈ U i) = U i := by ext; simp
  conv => lhs; rw [← q,← sum_boole]
  exact sum_congr rfl fun x _ => by by_cases m : x ∈ U i <;> simp [Draw.bit,m]

end
end Designs.Masks
