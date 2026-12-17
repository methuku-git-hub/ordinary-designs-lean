module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {r d : ℕ}


/-- There are d+1 classes of r points. The first class indexes the blocks. -/
abbrev Block (r d : ℕ) := Fin r × (Fin d → Fin r)
abbrev Table (r d : ℕ) := Fin d → Equiv.Perm (Fin r)

def Contains (A : Table r d) (e : Block r d) := ∀ j, A j e.1 = e.2 j

def meet (e f : Block r d) := e.1 = f.1 ∨ ∃ j, e.2 j = f.2 j

def tables (F T : Finset (Block r d)) :=
  univ.filter fun A : Table r d => (∀ f ∈ F, ¬Contains A f) ∧ ∀ e ∈ T, Contains A e

def remote (F : Finset (Block r d)) (e : Block r d) := F.filter fun f => ¬meet e f

theorem separate {A : Table r d} {e f : Block r d} (a : Contains A e) (b : Contains A f)
    (ne : e ≠ f) : ¬meet e f := by
  have distinct : e.1 ≠ f.1 := by
    intro eq
    exact ne (Prod.ext eq (funext fun j => by rw [← a,← b,eq]))
  rintro (eq | ⟨j,eq⟩)
  · exact distinct eq
  exact distinct ((A j).injective ((a j).trans (eq.trans (b j).symm)))

def free (T : Finset (Block r d)) (j : Fin d) := univ \ T.image fun f => f.2 j
abbrev Replacements (T : Finset (Block r d)) := (j : Fin d) → ↥(free T j)

theorem replacement_count (T : Finset (Block r d)) :
    (r-T.card)^d ≤ Fintype.card (Replacements T) := by
  rw [Fintype.card_pi]
  have le (j : Fin d) (_ : j ∈ univ) :
      r-T.card ≤ Fintype.card ↥(free T j) := by
    rw [Fintype.card_coe,free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left card_image_le _
  simpa using prod_le_prod le

def swap (e : Block r d) (y : Fin d → Fin r) (A : Table r d) : Table r d :=
  fun j => (A j).trans (Equiv.swap (e.2 j) (y j))

theorem undo (e : Block r d) (y : Fin d → Fin r) (A : Table r d) :
    swap e y (swap e y A) = A := by
  funext j
  apply Equiv.ext
  intro x
  simp [swap]

theorem read {e : Block r d} {A : Table r d} (h : Contains A e) (y : Fin d → Fin r)
    (j : Fin d) : swap e y A j e.1 = y j := by
  simp [swap,h j]

theorem previous {e f : Block r d} {A : Table r d} (he : Contains A e) (ne : ¬meet e f)
    {y : Fin d → Fin r} (h : Contains (swap e y A) f) : Contains A f := by
  intro j
  have a : A j f.1 ≠ e.2 j := fun eq => ne (Or.inl
    ((A j).injective ((he j).trans eq.symm)))
  have b : A j f.1 ≠ y j := by
    intro eq
    have val := h j
    simp only [swap,Equiv.trans_apply,eq,Equiv.swap_apply_right] at val
    exact ne (Or.inr ⟨j,val⟩)
  simpa only [swap,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b] using h j

theorem switching (F T : Finset (Block r d)) (e : Block r d) (fresh : e ∉ T) :
    (tables F (insert e T)).card * (r-T.card)^d ≤ (tables (remote F e) T).card := by
  let f := fun z : Table r d × Replacements T => swap e (fun j => (z.2 j).val) z.1
  apply (Nat.mul_le_mul_left _ (replacement_count T)).trans
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨_,avoid,inc⟩ := mem_filter.mp (mem_product.mp hz).1
    have he := inc e (mem_insert_self _ _)
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro g hg hg'
      obtain ⟨a,b⟩ := mem_filter.mp hg
      exact avoid g a (previous he b hg')
    intro g hg j
    have eq := inc g (mem_insert_of_mem hg)
    have a : g.2 j ≠ e.2 j := fun h => separate he eq (fun ne => fresh (ne.symm ▸ hg))
      (Or.inr ⟨j,h.symm⟩)
    have b : g.2 j ≠ (z.2 j).val := fun h =>
      (mem_sdiff.mp (z.2 j).property).2 (mem_image.mpr ⟨g,hg,h⟩)
    simp only [f,swap,Equiv.trans_apply,eq j,Equiv.swap_apply_of_ne_of_ne a b]
  rintro ⟨A,x⟩ hx ⟨B,y⟩ hy eq
  have ax := (mem_filter.mp (mem_product.mp hx).1).2.2 e (mem_insert_self _ _)
  have by' := (mem_filter.mp (mem_product.mp hy).1).2.2 e (mem_insert_self _ _)
  change swap e (fun j => (x j).val) A = swap e (fun j => (y j).val) B at eq
  have same : x = y := by
    funext j
    apply Subtype.ext
    rw [← read ax (fun j => (x j).val) j,← read by' (fun j => (y j).val) j,eq]
  subst y
  have h := congrArg (swap e (fun j => (x j).val)) eq
  rw [undo,undo] at h
  subst B
  rfl

end
end Designs.Transversal
