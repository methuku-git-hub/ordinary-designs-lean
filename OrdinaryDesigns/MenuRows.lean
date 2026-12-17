module

public import OrdinaryDesigns.PickRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

open Pattern Balance Extension
variable {C J : ℕ} {T : Face n k} {B : Family n t} {F : Family n k}

def others (e : Face n t) (T : Face n k) := (covered t {T}).erase e

def offers (A : Family n t) (F : Family n k) (e : Face n t) :=
  univ.filter fun T => T ∉ F ∧ e.val ⊆ T.val ∧ others e T ⊆ A

theorem offer_options (A : Family n t) (F : Family n k) (e : Face n t) :
    (offers A F e).card = (options A F e).card := by
  symm
  apply card_bij (fun U _ => U.val)
  · intro U h
    obtain ⟨_,m,j,z⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,m,j,?_⟩
    intro g a
    obtain ⟨ne,hg⟩ := mem_erase.mp a
    obtain ⟨T,w,s⟩ := Thin.cover_mem.mp hg
    exact (z g ((mem_singleton.mp w) ▸ s)).resolve_left ne
  · exact fun _ _ _ _ h => Subtype.ext h
  intro T h
  obtain ⟨_,i,j,z⟩ := mem_filter.mp h
  exact ⟨⟨T,j⟩,mem_filter.mpr ⟨mem_univ _,i,j,fun g a => or_iff_not_imp_left.mpr fun ne =>
    z (mem_erase.mpr ⟨ne,Thin.cover_mem.mpr ⟨T,mem_singleton_self _,a⟩⟩)⟩,rfl⟩

theorem offer_star (F : Family n k) (m : e ∈ A) :
    offers A F e = Draw.star (legal A F) e := by
  ext T
  simp only [offers,Draw.star,legal,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨out,sub,o⟩
    refine ⟨⟨out,fun f h => ?_⟩,sub⟩
    by_cases ne : f = e
    · exact ne ▸ m
    exact o (mem_erase.mpr ⟨ne,Thin.cover_mem.mpr ⟨T,mem_singleton_self _,h⟩⟩)
  rintro ⟨⟨out,o⟩,s⟩
  refine ⟨out,s,?_⟩
  intro f h
  obtain ⟨U,mU,r⟩ := Thin.cover_mem.mp (mem_of_mem_erase h)
  exact o _ ((mem_singleton.mp mU) ▸ r)

def useful (b : Bool) (P : Family n t) (e : Face n t) (T : Face n k) : Prop :=
  if b then others e T ⊆ P else Disjoint (others e T) P

def event (b₀ : Bool) (tiles : Finset (Family n t)) (e : Face n t)
    (T : Face n k) (X : Family n t) := useful b₀ (picked (b k t) tiles X) e T

def reads (tiles : Finset (Family n t)) (e : Face n t) (T : Face n k) :=
  expand tiles (others e T)

theorem reads_bound (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (e : Face n t) (T : Face n k) :
    (reads tiles e T).card ≤ (1+h^t)*b k t :=
  (expand_bound sep (fun _ z => tile_size_bound sh z) _).trans
    (Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans (single_size _ _)))

theorem use_of_insert {α ι : Type} [d : DecidableEq α] {I : Finset ι}
    {S : ι → Finset α} {P : ι → Finset α → Prop}
    (h : ∀ i ∈ I, ∀ x ∉ S i, ∀ X, P i (insert x X) ↔ P i X) :
    Uses I S P := by
  rw [show d = (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim _ _] at h
  exact h

theorem uses (b₀ : Bool) (K : Family n k) (tiles : Finset (Family n t)) (e : Face n t) :
    Uses K (reads tiles e) (event b₀ tiles e) := by
  apply use_of_insert
  intro T _ x no X
  have a {y} (i : y ∈ others e T) := unaffected (b k t) x no X i
  cases b₀
  · simp only [event,useful,Bool.false_eq_true,ite_false,disjoint_left]
    exact ⟨fun z y i j => z i ((a i).mpr j),fun z y i j => z i ((a i).mp j)⟩
  exact ⟨fun z y i => (a i).mp (z i),fun z y i => (a i).mpr (z i)⟩

theorem reverse_expand {x : Face n t} (m : x ∈ expand tiles W) :
    ∃ f ∈ expand tiles {x}, f ∈ W := by
  rcases mem_union.mp m with i|i
  · exact ⟨x,mem_union_left _ (mem_singleton_self _),i⟩
  obtain ⟨T,j,v⟩ := mem_biUnion.mp i
  obtain ⟨k,d⟩ := mem_filter.mp j
  obtain ⟨f,w,s⟩ := not_disjoint_iff.mp d
  exact ⟨f,mem_union_right _ (mem_biUnion.mpr ⟨T,mem_filter.mpr
    ⟨k,not_disjoint_iff.mpr ⟨x,mem_singleton_self _,v⟩⟩,s⟩),w⟩

end
end Designs.Trimming
