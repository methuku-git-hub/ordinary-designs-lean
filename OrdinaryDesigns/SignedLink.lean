module

public import OrdinaryDesigns.SignedBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {X U : Finset (Fin n)}
  {v : Face n t → ℤ} {z : Face n k → ℤ} {x : Fin n}

def adjoin (e : Face n t) (h : x ∉ e.val) : Face n (t+1) :=
  ⟨insert x e.val,by rw [card_insert_of_notMem h,e.property]⟩

def remove (f : Face n (t+1)) (h : x ∈ f.val) : Face n t :=
  ⟨f.val.erase x,by rw [card_erase_of_mem h,f.property,Nat.add_sub_cancel]⟩

theorem insert_remove (f : Face n (t+1)) (h : x ∈ f.val) :
    adjoin (remove f h) (show x ∉ (remove f h).val from notMem_erase _ _) = f :=
  Subtype.ext (insert_erase h)

theorem remove_insert (e : Face n t) (h : x ∉ e.val) :
    remove (adjoin e h) (show x ∈ (adjoin e h).val from mem_insert_self _ _) = e :=
  Subtype.ext (erase_insert h)

def link (x : Fin n) (v : Face n (t+1) → ℤ) (e : Face n t) :=
  if h : x ∉ e.val then v (adjoin e h) else 0

def lift (x : Fin n) (v : Face n t → ℤ) (f : Face n (t+1)) :=
  if h : x ∈ f.val then v (remove f h) else 0

theorem link_lift (h : On (X.erase x) U j v) : link x (lift x v) = v := by
  funext e
  by_cases a : x ∉ e.val
  · have i : x ∈ (adjoin e a).val := mem_insert_self _ _
    rw [link,dite_eq_left a,lift,dite_eq_left i,remove_insert]
  rw [link,dite_eq_right a]
  exact (show v e = 0 from by_contra fun ne => a fun b =>
    notMem_erase x X ((h e ne).1 b)).symm

theorem moment_link (v : Face n (t+1) → ℤ) (a : x ∉ U) :
    moment (link x v) U = moment v (insert x U) := by
  let Y := (univ : Family n t).filter fun e => U ⊆ e.val ∧ x ∉ e.val
  let Z := (univ : Family n (t+1)).filter fun f => insert x U ⊆ f.val
  have carry (e) (he : e ∈ Y) : adjoin e (mem_filter.mp he).2.2 ∈ Z := by
    exact mem_filter.mpr ⟨mem_univ _,insert_subset_insert x (mem_filter.mp he).2.1⟩
  have first : moment (link x v) U = ∑ e ∈ Y, link x v e := by
    unfold moment
    symm
    apply sum_subset
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    intro e he no
    have d : ¬ x ∉ e.val := fun i => no (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,i⟩)
    exact dite_eq_right d
  rw [first]
  apply sum_bij (fun e he => adjoin e (mem_filter.mp he).2.2) carry
  · intro e he f hf eq
    apply Subtype.ext
    have b := congrArg (fun z : Face n (t+1) => z.val.erase x) eq
    simpa only [adjoin,erase_insert (mem_filter.mp he).2.2,
      erase_insert (mem_filter.mp hf).2.2] using b
  · intro f hf
    obtain ⟨hit,inc⟩ := insert_subset_iff.mp (mem_filter.mp hf).2
    have h : remove f hit ∈ Y :=
      mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨inc,a⟩,notMem_erase _ _⟩
    exact ⟨_,h,insert_remove f hit⟩
  intro e he
  rw [link,dite_eq_left (mem_filter.mp he).2.2]

theorem link_integral {v : Face n (t+1) → ℤ} (div : Integral (k+1) v) :
    Integral k (link x v) := by
  intro S s
  by_cases h : x ∈ S
  · have zero : moment (link x v) S = 0 := by
      apply sum_eq_zero
      intro e he
      rw [link,dite_eq_right (not_not.mpr ((mem_filter.mp he).2 h))]
    rw [zero]
    exact dvd_zero _
  rw [moment_link v h]
  have a := div (insert x S) (by rw [card_insert_of_notMem h]; omega)
  simpa only [card_insert_of_notMem h,L,Nat.add_sub_add_right] using a

theorem shadow_lift {z : Face n k → ℤ} (h : On (X.erase x) U j z)
    (e : Face n (t+1)) (hit : x ∈ e.val) :
    shadow (t+1) (lift x z) e = shadow t z (remove e hit) := by
  have eq := moment_link (lift x z) (notMem_erase x e.val)
  rw [link_lift h,insert_erase hit] at eq
  exact eq.symm

end
end Designs.Signed
