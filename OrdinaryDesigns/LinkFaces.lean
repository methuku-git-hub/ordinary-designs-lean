module

public import OrdinaryDesigns.LiveComplex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l D : ℕ} {G : Family n t} {S U : Finset (Fin n)}
  {e : Face n t} {u : Face n r}

/-- Keep the ambient set fixed. Points of S are missing vertices of the link. -/
def through (r : ℕ) (S : Finset (Fin n)) (G : Family n t) : Family n r :=
  univ.filter fun u => ∃ e ∈ G, e.val = S ∪ u.val

theorem separate (ht : S.card + r = t) (h : e.val = S ∪ u.val) : Disjoint S u.val := by
  apply disjoint_iff_inter_eq_empty.mpr
  have a := card_union_add_card_inter S u.val
  rw [← h,e.property,u.property] at a
  exact card_eq_zero.mp (by omega)

theorem apart (ht : S.card + r = t) (h : u ∈ through r S G) : Disjoint S u.val := by
  obtain ⟨e,_,a⟩ := (mem_filter.mp h).2
  exact separate ht a

def cut (ht : S.card + r = t) (e : Face n t) (s : S ⊆ e.val) : Face n r :=
  ⟨e.val \ S,by rw [card_sdiff_of_subset s,e.property,← ht,Nat.add_sub_cancel_left]⟩

def joinFace (ht : S.card + r = t) (u : Face n r) (d : Disjoint S u.val) : Face n t :=
  ⟨S ∪ u.val,by rw [card_union_of_disjoint d,u.property,ht]⟩

theorem cut_spec (ht : S.card + r = t) (e : Face n t) (s : S ⊆ e.val) :
    e.val = S ∪ (cut ht e s).val := by
  change e.val = S ∪ (e.val \ S)
  rw [union_comm,sdiff_union_of_subset s]

theorem unique_cut (ht : S.card + r = t) (s : S ⊆ e.val) (eq : e.val = S ∪ u.val) :
    cut ht e s = u := by
  apply Subtype.ext
  change e.val \ S = u.val
  have dj := separate ht eq
  rw [eq]
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_right.mp dj h⟩⟩

theorem cut_mem (ht : S.card + r = t) (s : S ⊆ e.val) :
    cut ht e s ∈ through r S G ↔ e ∈ G := by
  constructor
  · intro h
    obtain ⟨v,hv,a⟩ := (mem_filter.mp h).2
    exact (show v = e from Subtype.ext (a.trans (cut_spec ht e s).symm)) ▸ hv
  exact fun h => mem_filter.mpr ⟨mem_univ _,e,h,cut_spec ht e s⟩

theorem through_degree (ht : S.card + r = t) (G : Family n t) (dj : Disjoint S U) :
    degree (through r S G) U = degree G (S ∪ U) := by
  symm
  unfold degree
  apply card_bij (fun e h => cut ht e (subset_union_left.trans (mem_filter.mp h).2))
  · intro e h
    obtain ⟨he,s⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(cut_mem ht _).mpr he,fun x hx =>
      mem_sdiff.mpr ⟨s (mem_union_right _ hx),disjoint_right.mp dj hx⟩⟩
  · intro e he f hf a
    apply Subtype.ext
    exact (cut_spec ht e (subset_union_left.trans (mem_filter.mp he).2)).trans
      ((congrArg (fun u : Face n r => S ∪ u.val) a).trans
        (cut_spec ht f (subset_union_left.trans (mem_filter.mp hf).2)).symm)
  intro u hu
  obtain ⟨h,s⟩ := mem_filter.mp hu
  obtain ⟨e,he,eq⟩ := (mem_filter.mp h).2
  have sub : S ∪ U ⊆ e.val := by rw [eq]; exact union_subset_union (Subset.refl _) s
  exact ⟨e,mem_filter.mpr ⟨he,sub⟩,unique_cut ht _ eq⟩

theorem dvd_iff : Divisible k (loadOf G) ↔
    ∀ j < t, ∀ U : Face n j, L k t j ∣ degree G U.val := by
  have eq (j) (U : Face n j) :
      (∑ e : Face n t with U.val ⊆ e.val, loadOf G e) = degree G U.val := by
    simp only [loadOf,← card_filter,filter_filter,degree]
    congr 1
    ext e
    simp [and_comm]
  simp only [Divisible,eq]

theorem through_div (ht : S.card + r = t) (hk : S.card + l = k)
    (div : Divisible k (loadOf G)) : Divisible l (loadOf (through r S G)) := by
  rw [dvd_iff]
  intro j hj U
  by_cases d : Disjoint S U.val
  · let W : Face n (S.card+j) := ⟨S ∪ U.val, by rw [card_union_of_disjoint d,U.property]⟩
    have h := dvd_iff.mp div (S.card+j) (by omega) W
    rw [L,show k-(S.card+j) = l-j by omega,show t-(S.card+j) = r-j by omega] at h
    rw [through_degree ht G d]
    exact h
  have z : ((through r S G).filter fun u => U.val ⊆ u.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    exact d ((apart ht a).mono_right b)
  rw [degree,z,card_empty]
  exact dvd_zero _

theorem through_dense (ht : S.card + r = t) (dense : Dense D G)
    (active : ∃ e ∈ G, S ⊆ e.val) : Dense D (through r S G) := by
  obtain ⟨C,_,down,rows,ext⟩ := dense
  obtain ⟨e,h,s⟩ := active
  let Y := (univ : Finset (Finset (Fin n))).filter fun U => Disjoint S U ∧ S ∪ U ∈ C
  have he : S ∈ C := (down _ ((rows e).mp h)).2 _ s
  refine ⟨Y,by simp [Y,he],?_,?_,?_⟩
  · intro U hu
    obtain ⟨_,d,c⟩ := mem_filter.mp hu
    have a := (down _ c).1
    rw [card_union_of_disjoint d] at a
    exact ⟨by omega,fun V hv => mem_filter.mpr ⟨mem_univ _,d.mono_right hv,
      (down _ c).2 _ (union_subset_union (Subset.refl _) hv)⟩⟩
  · intro u
    constructor
    · intro h
      obtain ⟨f,hf,eq⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,separate ht eq,by rw [← eq]; exact (rows f).mp hf⟩
    intro h
    obtain ⟨_,d,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,joinFace ht u d,(rows _).mpr c,rfl⟩
  intro U hu lt
  obtain ⟨_,dj,c⟩ := mem_filter.mp hu
  apply le_trans _ (ext _ c (by rw [card_union_of_disjoint dj]; omega))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,or_iff_not_imp_left.mpr fun a b => ?_⟩
  have no := not_or.mp (mt mem_union.mpr a)
  apply (mem_filter.mp hx).2.resolve_left no.2
  exact mem_filter.mpr ⟨mem_univ _,disjoint_insert_right.mpr ⟨no.1,dj⟩,by
    rw [union_insert]; exact b⟩

end
end Designs.Link
