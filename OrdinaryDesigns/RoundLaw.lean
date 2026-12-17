module

public import OrdinaryDesigns.RoundUpdate
public import OrdinaryDesigns.ConditionalLaw
public import OrdinaryDesigns.JoinRepair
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

variable {a : ℝ}

theorem update (reg : Regular C ε D G F X E u) (s : Scale C (b k t) D ε θ δ p)
    (sub : A ⊆ E) (ok : success E u G p (δ*θ*D) A) :
    Regular C (nextError (b k t) ε θ δ) (factor (b k t) θ*D)
      (G \ covered t (A.image u)) F X (remove E u (covered t (A.image u))) u := by
  have acc (v : Face n t) (hv : v ∈ G \ covered t (A.image u)) :
      -(nextError (b k t) ε θ δ * (factor (b k t) θ*D)) ≤ score E u v A - factor (b k t) θ*D ∧
        score E u v A - factor (b k t) θ*D ≤ nextError (b k t) ε θ δ * (factor (b k t) θ*D) := by
    have good := lt_of_not_ge (show ¬δ*θ*D ≤ |score E u v A - Coin.mean E p (score E u v)|
      from ok (.inr v) (tests_right.mpr (mem_sdiff.mp hv).1))
    exact abs_le.mp (s.advance (reg.low v (mem_sdiff.mp hv).1)
      (reg.high v (mem_sdiff.mp hv).1) (mean_bound reg s v) good.le)
  refine ⟨fun _ hi => removed_good reg.good hi,
    fun _ hi => reg.present _ (mem_filter.mp hi).1,?_,?_,?_⟩
  · intro v hv
    rw [surviving_star sub (mem_sdiff.mp hv).2]
    have h := (acc v hv).1
    unfold score at h
    linarith only [h]
  · intro v hv
    rw [surviving_star sub (mem_sdiff.mp hv).2]
    have h := (acc v hv).2
    unfold score at h
    linarith only [h]
  intro v f ne
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans
    (reg.pairs v f ne)

def StepLaw (C : ℕ) (ε D r : ℝ) (G : Family n t) (F X : Family n k)
    (u : ι → Face n k) :=
  ∃ (σ : Type) (_ : Fintype σ) (V : σ → Family n t) (S : σ → Finset ι) (w : σ → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, V i ⊆ G ∧ Residual.Partial (Residual.loadOf G) (Residual.loadOf (V i)) F X ∧
      Regular C ε D (V i) F X (S i) u) ∧
    ∀ W ⊆ G, ∑ i with W ⊆ V i, w i ≤ exp (-r*W.card)

theorem filter_equal {α : Type} {D : Finset α} {p : α → Prop} {a b : DecidablePred p} :
    @Finset.filter α p a D = @Finset.filter α p b D := by
  rw [Subsingleton.elim a b]

theorem round (reg : Regular C ε D G F X E u)
    (s : Feasible C (b k t) D ε θ δ p a) :
    StepLaw C (nextError (b k t) ε θ δ) (factor (b k t) θ*D)
      (reward (b k t) θ) G F X u := by
  obtain ⟨σ,inst,U,w,pos,norm,valid,eq⟩ := Local.restrict s.rate s.prob (admissible reg s).positive
  refine ⟨σ,inst,(fun i => G \ covered t ((U i).image u)),
    (fun i => remove E u (covered t ((U i).image u))),w,pos,norm,?_,?_⟩
  · intro i
    obtain ⟨sub,ok⟩ := valid i
    refine ⟨sdiff_subset,partial_pack ?_ ?_ (packing ok sub),update reg s.toScale sub ok⟩
    · intro T hT
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hT
      exact reg.good j (sub hj)
    intro T hT
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hT
    exact reg.present j (sub hj)
  intro W sub
  have iff (i : σ) (_ : i ∈ univ) :=
    untouched (u := u) (valid i).1 sub
  rw [filter_congr iff]
  apply le_trans _ (survival reg s sub)
  have he := eq (fun A => Disjoint (zone E u W) A)
  apply le_of_eq
  refine Eq.trans ?_ he
  apply sum_congr _ (fun _ _ => rfl)
  exact filter_equal

end
end Designs.Round
