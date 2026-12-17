module

public import OrdinaryDesigns.Lists
public import OrdinaryDesigns.Incidence
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t : ℕ}

/-- One simultaneous draw at each row. -/
abbrev Column (n k t : ℕ) := Lists n k t 1

def root (ht : t ≤ k) (T : Face n k) : Face n t :=
  let s := exists_subset_card_eq (s := T.val) (n := t) (T.property.symm ▸ ht)
  ⟨s.choose, s.choose_spec.2⟩

theorem incident (ht : t ≤ k) (T : Face n k) : (root ht T).val ⊆ T.val :=
  (exists_subset_card_eq (s := T.val) (n := t) (T.property.symm ▸ ht)).choose_spec.1

def atRow (ht : t ≤ k) (S : Family n k) (e : Face n t) (T : Candidate k e) : Prop :=
  T.val ∈ S ∧ root ht T.val = e

/-- Overwrite just one designated coordinate of each block. Distinct blocks
of a packing cannot compete for the same coordinate. -/
def overlay (ht : t ≤ k) (S : Family n k) (x : Column n k t) : Column n k t :=
  fun e j => if h : ∃ T, atRow ht S e T then h.choose else x e j

theorem forced {S : Family n k} (ht : t ≤ k) (pack : IsPacking t S)
    (x : Column n k t) {T : Face n k} (hT : T ∈ S) :
    (overlay ht S x (root ht T) 0).val = T := by
  have h : ∃ V, atRow ht S (root ht T) V := ⟨⟨T,incident ht T⟩,hT,rfl⟩
  rw [overlay, dite_eq_left h]
  have he := (degree_le_delta S (root ht T)).trans pack
  exact card_le_one.mp he _ (mem_filter.mpr ⟨h.choose_spec.1,h.choose.property⟩)
    _ (mem_filter.mpr ⟨hT,incident ht T⟩)

theorem original (ht : t ≤ k) (S : Family n k) (x : Column n k t) (e : Face n t)
    (h : ¬∃ T, atRow ht S e T) : overlay ht S x e 0 = x e 0 := by
  rw [overlay, dite_eq_right h]

theorem overlap {S T : Family n k} {x y : Column n k t} (ht : t ≤ k)
    (pack : IsPacking t T) (eq : overlay ht S x = overlay ht T y) :
    T ⊆ seen x ∪ (S ∩ T) := by
  intro V hv
  have ha : (overlay ht S x (root ht V) 0).val = V := eq.symm ▸ forced ht pack y hv
  by_cases h : ∃ U, atRow ht S (root ht V) U
  · rw [overlay, dite_eq_left h] at ha
    exact mem_union_right _ (mem_inter.mpr ⟨ha ▸ h.choose_spec.1,hv⟩)
  rw [original _ _ _ _ h] at ha
  exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨0,mem_univ _,ha⟩⟩)

def alphabet (ht : t ≤ k) (e : Face n t) : Candidate k e ≃ Fin (B n k t) :=
  Fintype.equivFinOfCardEq (by
    unfold Candidate
    rw [Fintype.card_subtype]
    exact full_degree e ht)

/-- A collision is encoded by one column and one free letter per common block. -/
theorem collisions (ht : t ≤ k) (S T : Family n k) :
    (univ.filter fun z : Column n k t × Column n k t =>
      overlay ht S z.1 = overlay ht T z.2).card ≤
        Fintype.card (Column n k t) * B n k t ^ (S ∩ T).card := by
  let W (z : Column n k t × Column n k t) : Column n k t :=
    fun e j => if ∃ U, atRow ht T e U then z.2 e j else z.1 e j
  let V (z : Column n k t × Column n k t) : ↥(S ∩ T) → Fin (B n k t) :=
    fun U => alphabet ht _ (z.1 (root ht U.val) 0)
  let c := fun z => (W z,V z)
  have size : (univ : Finset (Column n k t × (↥(S ∩ T) → Fin (B n k t)))).card =
      Fintype.card (Column n k t) * B n k t ^ (S ∩ T).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [← size]
  refine card_le_card_of_injOn c (fun _ _ => mem_univ _) ?_
  intro z hz w hw eq
  have ez := (mem_filter.mp hz).2
  have ew := (mem_filter.mp hw).2
  have localEq (e : Face n t) : z.1 e 0 = w.1 e 0 ∧ z.2 e 0 = w.2 e 0 := by
    have g : W z e 0 = W w e 0 := congrArg (fun p => p.1 e 0) eq
    have f : overlay ht S z.1 e 0 = overlay ht T z.2 e 0 := congrFun (congrFun ez e) 0
    have f' : overlay ht S w.1 e 0 = overlay ht T w.2 e 0 := congrFun (congrFun ew e) 0
    by_cases a : ∃ U, atRow ht T e U
    · simp only [W,ite_eq_left a] at g
      refine ⟨?_,g⟩
      by_cases b : ∃ U, atRow ht S e U
      · rw [overlay,overlay,dite_eq_left a,dite_eq_left b] at f
        have hu : b.choose.val ∈ S ∩ T := mem_inter.mpr
          ⟨b.choose_spec.1, f.symm ▸ a.choose_spec.1⟩
        have hg : V z ⟨_,hu⟩ = V w ⟨_,hu⟩ := congrArg (fun p => p.2 ⟨_,hu⟩) eq
        have e' := (alphabet ht _).injective hg
        change z.1 (root ht b.choose.val) 0 = w.1 (root ht b.choose.val) 0 at e'
        rw [b.choose_spec.2] at e'
        exact e'
      rw [original _ _ _ _ b,overlay,dite_eq_left a] at f f'
      exact f.trans f'.symm
    simp only [W,ite_eq_right a] at g
    refine ⟨g,?_⟩
    rw [original _ _ _ _ a] at f f'
    rw [← f,← f']
    by_cases b : ∃ U, atRow ht S e U
    · rw [overlay,overlay,dite_eq_left b,dite_eq_left b]
    rw [original _ _ _ _ b,original _ _ _ _ b,g]
  exact Prod.ext (funext fun e => funext fun j => by rw [Subsingleton.elim j 0]; exact (localEq e).1)
    (funext fun e => funext fun j => by rw [Subsingleton.elim j 0]; exact (localEq e).2)

end
end Designs.Sampling
