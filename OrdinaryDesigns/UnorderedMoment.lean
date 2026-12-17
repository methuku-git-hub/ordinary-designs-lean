module

public import OrdinaryDesigns.WeightMoment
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

theorem read_values [Fintype ι] (m : f ∈ readings V Y z) :
    V.image f = Y ∧ ∀ i ∉ V, f i = z i := (mem_filter.mp m).2

theorem place_superset (s : H ⊆ Y) (q : H ⊆ W) (sz : Y.card = W.card)
    (G : Family n t) :
    ∃ f ∈ placements G ∅ Y H id, Y.image f = W := by
  have sz' : (Y \ H).card = (W \ H).card := by
    rw [card_sdiff_of_subset s,card_sdiff_of_subset q,sz]
  obtain ⟨f,h⟩ := card_pos.mp ((Nat.factorial_pos _).trans_eq
    (readings_card sz' (id : Fin n → Fin n)).symm)
  obtain ⟨d,r⟩ := read_values h
  have fix (i) (e : i ∈ H ∨ i ∉ Y) : f i = id i := by
    apply r
    intro j
    obtain ⟨v,no⟩ := mem_sdiff.mp j
    exact e.elim no (· v)
  have a : H.image f = H := (image_congr (show ∀ i ∈ H, f i = id i from
    fun j i => fix j (Or.inl i))).trans image_id
  have fW : Y.image f = W := by
    calc
      _ = ((Y \ H) ∪ H).image f := by rw [sdiff_union_of_subset s]
      _ = W := by rw [image_union,a,d,sdiff_union_of_subset q]
  exact ⟨f,mem_placements.mpr ⟨card_image_iff.mp (by rw [fW,sz]),fix,
    fun _ m => (notMem_empty _ (mem_filter.mp m).1).elim⟩,fW⟩

theorem Counts.extension_moment (cnt : Counts G b a δ) (ap : 0 < a) (dl : δ ≤ 1)
    {d : ℕ} {T : Finset (Site n)} (bv : H.card+d ≤ b) (hn : b ≤ n)
    (inc : ∀ W ∈ T, H ⊆ W ∧ W.card = H.card+d) :
    ∑ W ∈ T, weight G a H W ≤ momentBound b*n^d := by
  obtain ⟨Y,s,_,eq⟩ := exists_subsuperset_card_eq (subset_univ H) (Nat.le_add_right H.card d)
    (by simpa using bv.trans hn : H.card+d ≤ (univ : Finset (Fin n)).card)
  have lim := cnt.weight_moment ap dl s (eq.trans_le bv)
    (Function.injective_id.injOn (s := (↑H : Set (Fin n))))
  rw [image_id,eq,Nat.add_sub_cancel_left] at lim
  apply le_trans _ lim
  apply Polymer.mass_bound (fun _ _ => by unfold weight; positivity) (fun f => Y.image f)
  intro W m
  obtain ⟨i,l⟩ := inc W m
  obtain ⟨f,k,q⟩ := place_superset s i (eq.trans l.symm) G
  exact ⟨f,k,q,by rw [q]⟩

end
end Designs.Pattern
