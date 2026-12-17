module

public import OrdinaryDesigns.RoundEvents
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

def weight (B : ℝ) := 4*B+2*B^2

def price (B θ p : ℝ) := 8*weight B*θ*p

theorem incidence_cost (reg : Regular C ε D G F X E u)
    (pos : 0 ≤ D) (small : ε ≤ 1) (a : ι) :
    (((tests E u G).filter fun i => a ∈ relevant E u i).card:ℝ) ≤ weight (b k t)*D := by
  let W := G.filter fun v => a ∈ support E u v
  have sub : ((tests E u G).filter fun i => a ∈ relevant E u i) ⊆
      conflicts t E u a ∪ W.image Sum.inr := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with l|r
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp l
      exact mem_union_left _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by simpa [relevant] using h⟩,rfl⟩)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp r
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩,rfl⟩)
  have cmp := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add
    (le_refl _) card_image_le)
  apply (Nat.cast_le.mpr cmp).trans
  rw [Nat.cast_add]
  unfold W weight
  linarith only [conflict_size reg pos small a,inverse_size reg pos small a]

theorem charges (reg : Regular C ε D G F X E u)
    (s : Scale C (b k t) D ε θ δ p) (z : ℝ) :
    Local.Budget (tests E u G) (bad E u p z) (relevant E u)
      (8*p^2) (price (b k t) θ p) := by
  refine ⟨by positivity,fun i _ => uses E u p z i,fun a => ?_⟩
  apply (mul_le_mul_of_nonneg_left (incidence_cost reg s.positive.le
    (s.small.trans (by norm_num)) a) (by positivity)).trans_eq
  rw [price,← s.eq]
  ring

theorem collision_cost
    (s : Scale C (b k t) D ε θ δ p)
    (cheap : price (b k t) θ p ≤ p/2) (tiny : 8*p^2 ≤ 1) (z : ℝ)
    (h : Sum.inl (i,j) ∈ tests E u G) :
    pr E p (bad (t := t) E u p z (.inl (i,j))) * exp (price (b k t) θ p *
      (relevant E u (Sum.inl (i,j) : Test ι n t)).card) ≤ 1-exp (-(8*p^2)) := by
  obtain ⟨⟨hi,hj⟩,ne,_⟩ := tests_left.mp h
  have le : 0 ≤ price (b k t) θ p := by
    have := s.step
    have := s.rate
    unfold price weight; positivity
  have h : exp (price (b k t) θ p * 2) ≤ 4 := by
    have b : |price (b k t) θ p * 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [s.prob]
    have t := (abs_le.mp (abs_exp_sub_one_sub_id_le b)).2
    have q := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at q
    linarith [(abs_le.mp b).2]
  rw [bad,pair_prob p hi hj ne,relevant,card_insert_of_notMem
    (show i ∉ ({j} : Finset ι) by simpa using ne),card_singleton,Nat.cast_add,Nat.cast_one,one_add_one_eq_two]
  apply le_trans _ (Local.price_lower (by positivity) tiny)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p)]

end
end Designs.Round
