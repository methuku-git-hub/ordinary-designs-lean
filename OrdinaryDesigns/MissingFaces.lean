module

public import OrdinaryDesigns.BernoulliTrials
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

def absent (j : ℕ) (Y : Finset (Finset (Fin n))) :=
  univ.filter fun e : Face n j => e.val ∉ Y

theorem missing_bound {Y : Finset (Finset (Fin n))} (zero : ∅ ∈ Y)
    (ext : ∀ S ∈ Y, S.card < t →
      E * (univ.filter fun x : Fin n => x ∈ S ∨ insert x S ∉ Y).card ≤ n)
    (j : ℕ) (le : j ≤ t) : E*(absent j Y).card ≤ j*n^j := by
  induction j with
  | zero =>
    have eq : absent 0 Y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e m
      exact (mem_filter.mp m).2 (by rw [card_eq_zero.mp e.property]; exact zero)
    simp [eq]
  | succ j ih =>
    let bad (e : Face n j) := univ.filter fun x : Fin n => x ∈ e.val ∨ insert x e.val ∉ Y
    let grow (e : Face n j) := (bad e).image fun x => insert x e.val
    have cover : (absent (j+1) Y).card ≤ (univ.biUnion grow).card := by
      apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e => Subtype.ext e)
      intro f m
      obtain ⟨x,i⟩ := card_pos.mp (show 0 < f.val.card by rw [f.property]; omega)
      let e := remove f i
      have z : insert x e.val = f.val := insert_erase i
      exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,.inr (by rw [z]; exact (mem_filter.mp m).2)⟩,z⟩⟩
    have per (e : Face n j) (_ : e ∈ univ) :
        E*(grow e).card ≤ (if e.val ∉ Y then E*n else 0) + n := by
      apply (Nat.mul_le_mul_left _ card_image_le).trans
      split
      · have c : (bad e).card ≤ n := by simpa using card_le_univ (bad e)
        exact (Nat.mul_le_mul_left E c).trans (Nat.le_add_right _ _)
      next h =>
        rw [zero_add]
        exact ext _ (not_not.mp h) (by rw [e.property]; omega)
    apply (Nat.mul_le_mul_left _ (cover.trans card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum per).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      card_univ,face_count,N]
    have c := ih (by omega)
    unfold absent at c
    rw [mul_left_comm,← mul_assoc]
    apply (Nat.add_le_add (Nat.mul_le_mul_right n c)
      (Nat.mul_le_mul_right n (Nat.choose_le_pow _ _))).trans_eq
    ring

theorem outside_count (host : Dense E G) : E*(univ \ G).card ≤ t*n^t := by
  obtain ⟨Y,zero,_,rows,ext⟩ := host
  have eq : univ \ G = absent t Y := by
    ext e
    simp [absent,rows]
  rw [eq]
  exact missing_bound zero ext _ le_rfl

theorem forbidden_count (ht : t ≤ k) (few : E*delta t F ≤ B n k t) :
    E*F.card ≤ n^k := by
  have h := lower_degree F (⟨∅,rfl⟩ : Face n 0) (Nat.zero_le t) ht
  have count : F.card ≤ n^t*delta t F := by simpa [degree] using h
  have b : B n k t ≤ n^(k-t) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  apply (Nat.mul_le_mul_left _ count).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (few.trans b)).trans_eq (by rw [← pow_add,Nat.add_sub_of_le ht])

end
end Designs.Trials
