module

public import OrdinaryDesigns.SignedDecomposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {R S U : Finset (Fin n)} {x : Fin n}
  {v : Face n t → ℤ} {a : Finset (Fin n) → ℤ}

variable {X V : Finset (Fin n)}

def attachWeights (k : ℕ) (U V : Finset (Fin n)) (v : Face n t → ℤ) (B : Face n k) :=
  ∑ e : Face n t with e.val ⊆ U ∧ B.val = e.val ∪ V, v e

theorem attach_trace (dis : Disjoint U V) (size : t + V.card = k)
    (e : Face n t) (inc : e.val ⊆ U) :
    shadow t (attachWeights k U V v) e = v e := by
  let B : Face n k := ⟨e.val ∪ V,by rw [card_union_of_disjoint (dis.mono_left inc),e.property,size]⟩
  have same (T : Face n k) (sub : e.val ⊆ T.val) (f : Face n t)
      (i : f.val ⊆ U) (eq : T.val = f.val ∪ V) : f = e := by
    have p : T.val ∩ U = f.val := by
      rw [eq,union_inter_distrib_right,inter_eq_left.mpr i,
        disjoint_iff_inter_eq_empty.mp dis.symm,union_empty]
    have s : e.val ⊆ f.val := by rw [← p]; exact subset_inter sub inc
    exact Subtype.ext (eq_of_subset_of_card_le s (f.property.trans e.property.symm).le).symm
  rw [shadow,moment,sum_eq_single_of_mem B (mem_filter.mpr ⟨mem_univ _,subset_union_left⟩)]
  · rw [attachWeights,sum_eq_single_of_mem e (mem_filter.mpr ⟨mem_univ _,inc,rfl⟩)]
    intro f m ne
    exact False.elim (ne (same B subset_union_left f (mem_filter.mp m).2.1 (mem_filter.mp m).2.2))
  intro T m ne
  apply sum_eq_zero
  intro f j
  obtain ⟨_,i,eq⟩ := mem_filter.mp j
  have t := same T (mem_filter.mp m).2 f i eq
  subst f
  exact False.elim (ne (Subtype.ext eq))

/-- The relative form for an arbitrary set of allowed internal rows.
Only nonzero internal rows of the given vector may occur on a used block. -/
theorem relative (hk : t ≤ k) (size : k+t ≤ (X \ U).card) (inc : U ⊆ X)
    (div : Integral k v) (sub : ∀ e, v e ≠ 0 → e.val ⊆ X) :
    ∃ z : Face n k → ℤ, shadow t z = v ∧
      ∀ B, z B ≠ 0 → B.val ⊆ X ∧ ∀ e : Face n t, e.val ⊆ B.val → e.val ⊆ U → v e ≠ 0 := by
  obtain ⟨V,inside,c⟩ := exists_subset_card_eq (show k-t ≤ (X \ U).card by omega)
  have dj : Disjoint U V := sdiff_disjoint.symm.mono_right inside
  let b := attachWeights k U V v
  have support (B) (h : b B ≠ 0) :
      B.val ⊆ X ∧ ∀ e : Face n t, e.val ⊆ B.val → e.val ⊆ U → v e ≠ 0 := by
    obtain ⟨f,m,nz⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨_,i,eq⟩ := mem_filter.mp m
    refine ⟨eq ▸ union_subset (i.trans inc) (inside.trans sdiff_subset),?_⟩
    intro e sub' u
    have p : B.val ∩ U = f.val := by
      rw [eq,union_inter_distrib_right,inter_eq_left.mpr i,
        disjoint_iff_inter_eq_empty.mp dj.symm,union_empty]
    have s : e.val ⊆ f.val := by rw [← p]; exact subset_inter sub' u
    exact (show f = e from Subtype.ext (eq_of_subset_of_card_le s
      (f.property.trans e.property.symm).le).symm) ▸ nz
  have bsub : On X ∅ 1 b := fun B h => ⟨(support B h).1,by simp⟩
  have vsub : On X ∅ 1 v := fun e h => ⟨sub e h,by simp⟩
  have zero (e : Face n t) (s : e.val ⊆ U) : (v - shadow t b) e = 0 :=
    sub_eq_zero.mpr (attach_trace dj (by omega : t+V.card = k) e s).symm
  obtain ⟨z,h,eq⟩ := external hk size (div.sub (shadow_integral t b))
    (fun e m => (vsub.sub (bsub.shadow t) e m).1) zero
  refine ⟨z+b,by rw [shadow_add,eq,sub_add_cancel],?_⟩
  intro B nonzero
  by_cases a : b B ≠ 0
  · exact support _ a
  obtain ⟨i,p⟩ := h B (by simpa [not_not.mp a] using nonzero)
  refine ⟨i,?_⟩
  intro e l g
  exact False.elim (p.not_ge (e.property.ge.trans (card_le_card (subset_inter l g))))

end
end Designs.Signed
