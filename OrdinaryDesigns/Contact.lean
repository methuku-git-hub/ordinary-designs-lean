module

public import OrdinaryDesigns.ServeMarks
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

def pieces (U : Face n (k-1)) (t : ℕ) := U.val.powersetCard (t-1)

def extras (V : Family n t) (U : Face n (k-1)) :=
  (pieces U t).biUnion fun S => (V.filter fun e => S ⊆ e.val).image fun e => U.val ∪ e.val

theorem extras_bound (V : Family n t) (U : Face n (k-1)) :
    (extras V U).card ≤ 2^k * delta (t-1) V := by
  apply card_biUnion_le.trans
  have one (S) (h : S ∈ pieces U t) :
      ((V.filter fun e => S ⊆ e.val).image fun e => U.val ∪ e.val).card ≤ delta (t-1) V :=
    card_image_le.trans (degree_le_delta V (⟨S,(mem_powersetCard.mp h).2⟩ : Face n (t-1)))
  apply (sum_le_sum one).trans
  rw [sum_const,Nat.nsmul_eq_mul,pieces,card_powersetCard,U.property]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

theorem foreign (k : ℕ) (out : v ∉ V) :
    degree (touching k V) v.val ≤
      degree (univ : Family n (k-1)) v.val * (2^k * delta (t-1) V) := by
  let D := (univ : Family n (k-1)).filter fun U => v.val ⊆ U.val
  have b : degree (touching k V) v.val ≤ (D.biUnion (extras V)).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro T ht
    obtain ⟨hT,hv⟩ := mem_filter.mp ht
    obtain ⟨e,he,hh⟩ := mem_biUnion.mp hT
    have et := (mem_filter.mp hh).2
    have ne : ¬e.val ⊆ v.val := fun sub => out ((Subtype.ext
      (eq_of_subset_of_card_le sub (by rw [v.property,e.property])) : e = v) ▸ he)
    obtain ⟨i,hi,ni⟩ := not_subset.mp ne
    let U : Face n (k-1) := ⟨T.val.erase i,by rw [card_erase_of_mem (et hi),T.property]⟩
    have du : U ∈ D := mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hv,ni⟩⟩
    have hp : e.val.erase i ∈ pieces U t :=
      mem_powersetCard.mpr ⟨erase_subset_erase i et,by rw [card_erase_of_mem hi,e.property]⟩
    refine mem_biUnion.mpr ⟨U,du,mem_biUnion.mpr ⟨_,hp,mem_image.mpr
      ⟨e,mem_filter.mpr ⟨he,erase_subset _ _⟩,?_⟩⟩⟩
    apply Subset.antisymm (union_subset (erase_subset _ _) et)
    intro j hj
    by_cases ji : j = i
    · exact mem_union_right _ (ji.symm ▸ hi)
    exact mem_union_left _ (mem_erase.mpr ⟨ji,hj⟩)
  apply b.trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun U _ => extras_bound V U).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  exact le_rfl

theorem contacts (hk : t < k) (hn : 2*k ≤ n) (out : v ∉ V)
    (small : L*m*delta (t-1) V ≤ n) :
    L*m*degree (touching k V) v.val ≤ 2^k*(2*k)*B n k t := by
  apply (Nat.mul_le_mul_left _ (foreign k out)).trans
  let h := degree (univ : Family n (k-1)) v.val
  calc
    _ = 2^k*(h*(L*m*delta (t-1) V)) := by unfold h; ring
    _ ≤ 2^k*(B n k t * (2*k)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ small).trans (shadow_bound hk hn v))
    _ = _ := by ring

end
end Designs.Repair
