module

public import OrdinaryDesigns.LostMoment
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

open Signed
variable {T : Finset (Site n)} {d : ℕ}

theorem Counts.spoiled_sets (cnt : Counts G b a δ) (ap : 0 < a) (dp : 0 < δ)
    (inc : A ⊆ G) (good : Supply A b a δ e) (m : e ∈ A)
    (bv : t+d ≤ b) (hn : b ≤ n)
    (sub : ∀ W ∈ T, e.val ⊆ W ∧ W.card = t+d ∧ spoiled G A W) :
    ∑ W ∈ T, weight G a e.val W ≤ momentBound b*δ*n^d := by
  obtain ⟨Y,s,_,eq⟩ := exists_subsuperset_card_eq (subset_univ e.val)
    (e.property.trans_le (Nat.le_add_right t d))
    (by simpa using bv.trans hn : t+d ≤ (univ : Finset (Fin n)).card)
  have lim := cnt.spoiled_moment ap dp inc good m s (eq.trans_le bv)
    (Function.injective_id.injOn (s := (↑e.val : Set (Fin n)))) image_id
  rw [eq,e.property,Nat.add_sub_cancel_left] at lim
  apply le_trans _ lim
  apply Polymer.mass_bound (fun _ _ => by unfold weight; positivity) (fun f => Y.image f)
  intro W l
  obtain ⟨i,h,v⟩ := sub W l
  obtain ⟨f,k,q⟩ := place_superset s i (eq.trans h.symm) G
  exact ⟨f,mem_filter.mpr ⟨k,by rw [q]; exact v⟩,q,by rw [q]⟩

def totalRows (G : Family n t) (W : Site n) := (G ∩ tile t W).card

def mark (G : Family n t) (a : ℝ) (W : Site n) := (a⁻¹)^(totalRows G W)

theorem present_eq (G : Family n t) (H W : Site n) :
    present G H W = (G ∩ tile t W) \ tile t H := by
  ext u
  constructor
  · intro m
    obtain ⟨i,l,o⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩,
      fun q => o (mem_filter.mp q).2⟩
  intro m
  obtain ⟨q,o⟩ := mem_sdiff.mp m
  obtain ⟨i,l⟩ := mem_inter.mp q
  exact mem_filter.mpr ⟨i,(mem_filter.mp l).2,fun b => o (mem_filter.mpr ⟨mem_univ _,b⟩)⟩

theorem mark_eq (ap : 0 < a) (base : tile t H ⊆ G) (s : H ⊆ W) :
    a^(H.card.choose t) * mark G a W = weight G a H W := by
  have sub : tile t H ⊆ G ∩ tile t W :=
    subset_inter base (fun _ j => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp j).2.trans s⟩)
  have e : totalRows G W = H.card.choose t + (present G H W).card := by
    rw [totalRows,present_eq,← tile_size,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
  rw [mark,weight,e,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ ap.ne',one_pow,one_mul]

end
end Designs.Pattern
