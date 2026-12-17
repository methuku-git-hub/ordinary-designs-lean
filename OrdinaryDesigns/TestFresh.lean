module

public import OrdinaryDesigns.TestReach
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

theorem sum_tight [DecidableEq α] [DecidableEq β] {T : Finset α} {f : α → Finset β}
    (h : (T.biUnion f).card = ∑ j ∈ T, (f j).card) :
    Set.PairwiseDisjoint (↑T : Set α) f := by
  intro u m v mv ne
  change u ∈ T at m
  change v ∈ T at mv
  have a : T.biUnion f = f u ∪ (T.erase u).biUnion f := by
    conv => lhs; rw [← insert_erase m,biUnion_insert]
  rw [a,← add_sum_erase _ _ m] at h
  have b := card_union_le (f u) ((T.erase u).biUnion f)
  have q := card_biUnion_le (s := T.erase u) (t := f)
  have c := card_union_eq_card_add_card.mp (b.antisymm (by omega))
  exact c.mono_right fun x hx => mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨Ne.symm ne,mv⟩,hx⟩

structure Fresh (R S : Site n) (F : Face n t → Site n) : Prop where
  disjoint : Disjoint S R
  core : Disjoint (R ∪ S) ((keys t R S).biUnion (extra F))
  pairs : Set.PairwiseDisjoint (↑(keys t R S) : Set (Face n t)) (extra F)

theorem fresh_of_size (ok : ∀ y, F y ∈ completions G k y.val)
    (size : (stage R S F).card = R.card+S.card+(keys t R S).card*(k-t)) :
    Fresh R S F := by
  let K := keys t R S
  change (R ∪ S ∪ K.biUnion (extra F)).card = R.card+S.card+K.card*(k-t) at size
  have q : (∑ y ∈ K, (extra F y).card) = K.card*(k-t) := by simp [card_extra ok]
  have j := card_biUnion_le (s := K) (t := extra F)
  have l := card_union_le (R ∪ S) (K.biUnion (extra F))
  have c := card_union_le R S
  refine ⟨(card_union_eq_card_add_card.mp (c.antisymm (by omega))).symm,
    card_union_eq_card_add_card.mp (l.antisymm (by omega)),sum_tight (j.antisymm (by omega))⟩

def chunk (F : Face n t → Site n) (y : Face n t) := (tile t (F y)).erase y

theorem chunk_size (ok : ∀ y, F y ∈ completions G k y.val) (y : Face n t) :
    (chunk F y).card = k.choose t - 1 := by
  obtain ⟨s,i,_⟩ := mem_completions.mp (ok y)
  have m : y ∈ tile t (F y) := mem_filter.mpr ⟨mem_univ _,i⟩
  rw [chunk,card_erase_of_mem m,tile_size,s]

theorem chunk_sub (m : u ∈ chunk F y) : u.val ⊆ F y :=
  (mem_filter.mp (mem_erase.mp m).2).2

theorem chunk_point (m : u ∈ chunk F y) : ∃ x ∈ u.val, x ∈ extra F y := by
  have a : ¬u.val ⊆ y.val := fun s => (mem_erase.mp m).1 (sub_equal s)
  obtain ⟨x,p,q⟩ := not_subset.mp a
  exact ⟨x,p,mem_sdiff.mpr ⟨chunk_sub m p,q⟩⟩

theorem Fresh.outside (h : Fresh R S F) (m : y ∈ keys t R S)
    (p : u ∈ chunk F y) : ¬u.val ⊆ R ∪ S := by
  obtain ⟨x,c,j⟩ := chunk_point p
  exact fun s => disjoint_left.mp h.core (s c) (mem_biUnion.mpr ⟨y,m,j⟩)

theorem Fresh.chunks (h : Fresh R S F) :
    Set.PairwiseDisjoint (↑(keys t R S) : Set (Face n t)) (chunk F) := by
  intro y m v l ne
  apply disjoint_left.mpr
  intro u p r
  obtain ⟨x,c,j⟩ := chunk_point p
  have nx : x ∉ v.val := fun g =>
    disjoint_left.mp h.core ((key_iff.mp l).1 g) (mem_biUnion.mpr ⟨y,m,j⟩)
  exact disjoint_left.mp (h.pairs m l ne) j (mem_sdiff.mpr ⟨chunk_sub r c,nx⟩)

end
end Designs.Testing
