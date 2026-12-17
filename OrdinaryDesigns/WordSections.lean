module

public import OrdinaryDesigns.WordTree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {E T : Finset (α × α)} {U S : Finset ι}
  {L : Finset (ι → α)} {i : ι} {e : α × α} {z : α}

/-- The edges outside S are fixed before the symbols on S are specified. -/
def Cert (E : Finset (α × α)) (U : Finset ι) (L : Finset (ι → α)) (S : Finset ι) :=
  ∃ edges : ι → α × α, (∀ i ∈ U, i ∉ S → edges i ∈ E) ∧
    ∀ a : ι → α, ∃ w ∈ L, ∀ i ∈ U,
      if i ∈ S then w i = a i else w i = (edges i).1 ∨ w i = (edges i).2

theorem down [Fintype α] (conn : Connected E) (p : 2 ≤ Fintype.card α)
    {V : Finset ι} (sub : V ⊆ S) (c : Cert E U L S) : Cert E U L V := by
  obtain ⟨f,edges,ext⟩ := c
  have pos : 0 < Fintype.card α := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨e,he,a⟩ := meets conn p x
  refine ⟨fun i => if i ∈ S then e else f i,?_,?_⟩
  · intro i hi _
    dsimp only
    split
    · exact he
    exact edges i hi (by assumption)
  intro b
  obtain ⟨w,hw,h⟩ := ext (fun i => if i ∈ V then b i else x)
  refine ⟨w,hw,?_⟩
  intro i hi
  have h' := h i hi
  by_cases v : i ∈ V
  · simpa only [ite_eq_left (sub v),ite_eq_left v] using h'
  by_cases s : i ∈ S
  · simp only [ite_eq_left s,ite_eq_right v] at h' ⊢
    rw [h']
    exact a.imp Eq.symm Eq.symm
  simpa only [ite_eq_right s,ite_eq_right v] using h'

def Fixed (U : Finset ι) (z : α) (L : Finset (ι → α)) :=
  ∀ w ∈ L, ∀ j ∉ U, w j = z

def alphabet (L : Finset (ι → α)) (i : ι) (w : ι → α) [Fintype ι] [Fintype α] :=
  univ.filter fun x => Function.update w i x ∈ L

variable [Fintype ι] [Fintype α]

def prefixes (i : ι) (z : α) : Finset (ι → α) :=
  univ.filter fun w => w i = z

def eitherEnd (L : Finset (ι → α)) (i : ι) (z : α) (e : α × α) :=
  (prefixes i z).filter fun w => Touch e (alphabet L i w)

def allEnds (L : Finset (ι → α)) (i : ι) (z : α) :=
  (prefixes i z).filter fun w => univ ⊆ alphabet L i w

theorem section_count (L : Finset (ι → α)) (i : ι) (z : α) :
    L.card = ∑ w ∈ prefixes i z, (alphabet L i w).card := by
  rw [← card_sigma]
  apply card_bij' (fun w _ => ⟨Function.update w i z,w i⟩)
    (fun a _ => Function.update a.1 i a.2)
  · intro w _
    simp
  · rintro ⟨w,x⟩ h
    have eq : w i = z := (mem_filter.mp (mem_sigma.mp h).1).2
    simp [← eq]
  · intro w h
    simp [prefixes,alphabet,h]
  intro a h
  exact (mem_filter.mp (mem_sigma.mp h).2).2

theorem split_last (L : Finset (ι → α)) (i : ι) (z : α) (tree : Tree E T univ) :
    L.card ≤ (∑ e ∈ T, (eitherEnd L i z e).card) + (allEnds L i z).card := by
  rw [section_count L i z]
  have h := sum_le_sum (s := prefixes i z) (fun w _ => tree.hits (alphabet L i w))
  simp only [univ_inter,sum_add_distrib,card_filter] at h
  simp only [eitherEnd,allEnds,card_filter]
  rw [sum_comm (s := T)]
  exact h

theorem shorter (h : Fixed (insert i U) z L) (w : ι → α)
    (hw : w ∈ prefixes i z) (a : (alphabet L i w).Nonempty) : ∀ j ∉ U, w j = z := by
  obtain ⟨x,hx⟩ := a
  intro j out
  by_cases eq : j = i
  · rw [eq]
    exact (mem_filter.mp hw).2
  have a := h _ (mem_filter.mp hx).2 j (by simp [out,eq])
  rwa [Function.update_of_ne eq] at a

theorem lift_either (out : i ∉ U) (sub : S ⊆ U) (he : e ∈ E)
    (c : Cert E U (eitherEnd L i z e) S) : Cert E (insert i U) L S := by
  obtain ⟨f,inE,ext⟩ := c
  have no : i ∉ S := fun h => out (sub h)
  refine ⟨Function.update f i e,?_,?_⟩
  · intro j hj n
    rcases mem_insert.mp hj with rfl | h
    · simpa only [Function.update_self] using he
    rw [Function.update_of_ne (show j ≠ i from fun a => out (a ▸ h))]
    exact inE _ h n
  intro a
  obtain ⟨w,hw,ok⟩ := ext a
  have both : ∃ x ∈ alphabet L i w, x = e.1 ∨ x = e.2 := by
    rcases (mem_filter.mp hw).2 with h | h
    · exact ⟨_,h,Or.inl rfl⟩
    exact ⟨_,h,Or.inr rfl⟩
  obtain ⟨x,hx,edge⟩ := both
  refine ⟨_,(mem_filter.mp hx).2,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · simpa only [ite_eq_right no,Function.update_self] using edge
  have ne : j ≠ i := fun eq => out (eq ▸ h)
  simpa only [Function.update_of_ne ne] using ok j h

theorem lift_all (out : i ∉ U) (c : Cert E U (allEnds L i z) S) :
    Cert E (insert i U) L (insert i S) := by
  obtain ⟨f,inE,ext⟩ := c
  refine ⟨f,?_,?_⟩
  · intro j hj n
    rcases mem_insert.mp hj with rfl | h
    · exact False.elim (n (mem_insert_self _ _))
    exact inE _ h (fun b => n (mem_insert_of_mem b))
  intro a
  obtain ⟨w,hw,ok⟩ := ext a
  have use : a i ∈ alphabet L i w := (mem_filter.mp hw).2 (mem_univ _)
  refine ⟨_,(mem_filter.mp use).2,?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · simp
  have ne : j ≠ i := fun eq => out (eq ▸ h)
  simpa only [Function.update_of_ne ne,mem_insert,ne,false_or] using ok j h

end
end Designs.Words
