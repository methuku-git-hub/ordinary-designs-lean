module

public import OrdinaryDesigns.Anchors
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

/-- The coefficient at e in the signed vector for S. In the expansion
over subsets of S only the term with outside points e ∩ S contributes. -/
def vector (a : Finset (Fin n) → ℤ) (t : ℕ) (S : Finset (Fin n)) (e : Face n t) :=
  (-1 : ℤ)^(S \ e.val).card * a (e.val \ S)

theorem Anchors.inside (h : Anchors R r a) {e : Face n t} (m : vector a t S e ≠ 0) :
    e.val ⊆ R ∪ S := by
  have sub : e.val \ S ⊆ R := by_contra fun b =>
    m (by rw [vector,h.off _ b,mul_zero])
  intro y hy
  exact mem_union.mpr (or_iff_not_imp_right.mpr fun no => sub (mem_sdiff.mpr ⟨hy,no⟩))

theorem Anchors.absent (h : Anchors R r a) (out : x ∉ R) (no : x ∉ S)
    (e : Face n t) (m : x ∈ e.val) : vector a t S e = 0 :=
  by_contra fun ne => (mem_union.mp (h.inside ne m)).elim out no

theorem Anchors.insert_vector (h : Anchors R r a) (out : x ∉ R) (no : x ∉ S) :
    vector a (t+1) (insert x S) = lift x (vector a t S) - vector a (t+1) S := by
  funext e
  rw [Pi.sub_apply,lift]
  by_cases m : x ∈ e.val
  · rw [dite_eq_left m,h.absent out no _ m,sub_zero]
    have u : insert x S \ e.val = S \ e.val.erase x := by
      ext i
      by_cases eq : i = x <;> simp [eq,m,no]
    have v : e.val \ insert x S = e.val.erase x \ S := by
      ext i
      by_cases eq : i = x <;> simp [eq]
    rw [vector,u,v]; rfl
  rw [dite_eq_right m,zero_sub]
  have u : insert x S \ e.val = insert x (S \ e.val) := by
    ext i
    by_cases eq : i = x <;> simp [eq,m]
  have v : e.val \ insert x S = e.val \ S := by
    ext i
    by_cases eq : i = x <;> simp [eq,m]
  rw [vector,u,v,card_insert_of_notMem (fun a => no (mem_sdiff.mp a).1),pow_succ,vector]
  ring

theorem lift_moment (v : Face n t → ℤ) (no : ∀ e, x ∈ e.val → v e = 0)
    (U : Finset (Fin n)) : moment (lift x v) U = moment v (U.erase x) := by
  have h : On (univ.erase x) ∅ 1 v := fun e ne =>
    ⟨subset_erase.mpr ⟨subset_univ _,fun m => ne (no e m)⟩,by simp⟩
  have eq := moment_link (lift x v) (notMem_erase x U)
  rw [link_lift h,insert_erase_eq_insert] at eq
  rw [eq]
  symm
  apply sum_subset
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,(insert_subset_iff.mp (mem_filter.mp m).2).2⟩
  intro e he b
  rw [lift,dite_eq_right]
  exact fun m => b (mem_filter.mpr ⟨mem_univ _,insert_subset m (mem_filter.mp he).2⟩)

end
end Designs.Signed
