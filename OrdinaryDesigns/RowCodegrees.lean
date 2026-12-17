module

public import OrdinaryDesigns.MixedRows
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

def interaction (G : Family n t) (a : ℝ) (I : Site n) (e u : Face n t) :=
  if e.val ∩ u.val = I then penalty G a e.val u.val else 0

theorem interaction_nn (ap : 0 < a) (e u : Face n t) : 0 ≤ interaction G a I e u := by
  unfold interaction penalty
  split <;> positivity

def codegree (G : Family n t) (a : ℝ) (I : Site n) (e e' : Face n t) :=
  ∑ u ∈ G, interaction G a I e u * interaction G a I e' u

theorem add_row_inj (m : H ∩ e.val = I) (l : H ∩ e'.val = I)
    (eq : H ∪ e.val = H ∪ e'.val) : e = e' := by
  have r (W : Site n) (m : H ∩ W = I) : (H ∪ W) \ H ∪ I = W := by
    rw [← m]
    ext j
    constructor
    · intro u
      rcases mem_union.mp u with p|p
      · exact (mem_union.mp (mem_sdiff.mp p).1).resolve_left (mem_sdiff.mp p).2
      exact (mem_inter.mp p).2
    intro u
    by_cases i : j ∈ H
    · exact mem_union_right _ (mem_inter.mpr ⟨i,u⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ u,i⟩)
  exact Subtype.ext (by rw [← r e.val m,← r e'.val l,eq])

theorem Counts.codegree (cnt : Counts G b a δ) (ap : 0 < a) (al : a ≤ 1) (dl : δ ≤ 1)
    (big : 3*t ≤ b) (hn : b ≤ n) (l : I.card < t) (s : e.val ∩ e'.val = I) :
    codegree G a I e e' ≤ momentBound b * reference t a I := by
  let H := e.val ∪ e'.val
  let T := G.filter fun u => e.val ∩ u.val = I ∧ e'.val ∩ u.val = I
  let F := fun u : Face n t => H ∪ u.val
  have meet (u) (m : u ∈ T) : H ∩ u.val = I := by
    obtain ⟨_,i,j⟩ := mem_filter.mp m
    rw [show H = e.val ∪ e'.val from rfl,union_inter_distrib_right,i,j,union_idempotent]
  have inj : Set.InjOn F ↑T := fun _ m _ m' => add_row_inj (meet _ m) (meet _ m')
  have size (W) (m : W ∈ T.image F) : H ⊆ W ∧ W.card = H.card + (t-I.card) := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp m
    refine ⟨subset_union_left,?_⟩
    have d := card_union_add_card_inter H u.val
    rw [meet _ h,u.property] at d
    unfold F
    omega
  have big' : H.card + (t-I.card) ≤ b := by
    have v : H.card ≤ t+t := (card_union_le _ _).trans (by rw [e.property,e'.property])
    omega
  have lim := cnt.extension_moment ap dl big' hn size
  rw [sum_image inj] at lim
  calc
    _ ≤ ∑ u ∈ T, a*weight G a H (F u) := by
      rw [Pattern.codegree]
      unfold T
      rw [sum_filter]
      apply sum_le_sum
      intro u m
      by_cases i : e.val ∩ u.val = I
      · by_cases j : e'.val ∩ u.val = I
        · simp only [interaction,i,j,ite_true,true_and]
          exact mixed_joint ap al m l s i j
        simp [interaction,j]
      simp [interaction,i]
    _ ≤ _ := by
      rw [← mul_sum,reference]
      exact (mul_le_mul_of_nonneg_left lim ap.le).trans_eq (by ring)

end
end Designs.Pattern
