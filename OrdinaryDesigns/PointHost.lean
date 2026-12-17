module

public import OrdinaryDesigns.AverageLists
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section

variable {n k t d r K Y D κ M : ℕ} {G R : Family n t}

variable {A U : Family n 1} {g : Face n 1 → ℕ}

theorem points (n : ℕ) : (univ : Family n 1).card = n := by
  rw [card_univ,face_count,N,Nat.choose_one_right]

theorem dense (enough : D*(n-A.card) ≤ n) : Dense D A := by
  let X := insert (∅ : Finset (Fin n)) (A.image Subtype.val)
  have row (e : Face n 1) : e ∈ A ↔ e.val ∈ X := by
    constructor
    · exact fun h => mem_insert_of_mem (mem_image.mpr ⟨e,h,rfl⟩)
    intro h
    rcases mem_insert.mp h with empty | he
    · have eq := e.property
      rw [empty,card_empty] at eq
      omega
    obtain ⟨f,hf,eq⟩ := mem_image.mp he
    exact (Subtype.ext eq : f = e) ▸ hf
  refine ⟨X,mem_insert_self _ _,?_,row,?_⟩
  · intro W hw
    have sz : W.card ≤ 1 := by
      rcases mem_insert.mp hw with empty | he
      · simp [empty]
      obtain ⟨f,_,rfl⟩ := mem_image.mp he
      exact f.property.le
    refine ⟨sz,fun V inc => ?_⟩
    by_cases e : V = ∅
    · rw [e]; exact mem_insert_self _ _
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    exact (eq_of_subset_of_card_le inc (by omega)).symm ▸ hw
  intro W _ small
  have e : W = ∅ := card_eq_zero.mp (by omega)
  subst W
  apply le_trans _ enough
  apply Nat.mul_le_mul_left
  rw [show n-A.card = (univ \ A).card by rw [card_sdiff_of_subset (subset_univ _),points]]
  apply card_le_card_of_injOn (fun x => (⟨{x},card_singleton _⟩ : Face n 1))
  · intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => ((mem_filter.mp hx).2.resolve_left
      (notMem_empty x)) ((row _).mp h)⟩
  intro x _ y _ h
  exact singleton_injective (congrArg Subtype.val h)

def active (g : Face n 1 → ℕ) := univ.filter fun e => g e = 1

theorem load (one : ∀ e, g e ≤ 1) : loadOf (active g) = g := by
  funext e
  simp only [loadOf,active,mem_filter,mem_univ,true_and]
  have := one e
  split <;> omega

theorem missing (off : ∀ e, e ∉ U → g e = 1) :
    n-(active g).card ≤ delta 0 U := by
  have sub : univ \ active g ⊆ U := by
    intro e he
    by_contra bad
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,off e bad⟩)
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),points] at le
  apply le.trans
  have d := degree_le_delta U (⟨∅,rfl⟩ : Face n 0)
  simpa [degree] using d

end
end Designs.Protect
