module

public import OrdinaryDesigns.LossRows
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

variable {x : Lists n k t m} {z : Bits n t m} {a : ℝ} {C J H : ℕ}

theorem loss_count (pair : Codegrees C x z) (nv : v ∉ W) :
    (star (live z) (block x) v).card ≤
      (star (remove (live z) (block x) W) (block x) v).card +
        (adjacent W (sample x z) v).card*C := by
  let A := adjacent W (sample x z) v
  let R := remove (live z) (block x) W
  let D (f : Face n t) := joint (live z) (block x) v f
  have sub : star (live z) (block x) v ⊆ star R (block x) v ∪ A.biUnion D := by
    intro i hi
    obtain ⟨alive,atv⟩ := mem_filter.mp hi
    by_cases ok : ∀ f ∈ W, ¬ f.val ⊆ (block x i).val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨alive,ok⟩,atv⟩)
    push Not at ok
    obtain ⟨f,hf,h⟩ := ok
    have mem : f ∈ A := mem_inter.mpr ⟨hf,cover_mem.mpr
      ⟨_,mem_filter.mpr ⟨block_mem alive,atv⟩,h⟩⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨f,mem,mem_filter.mpr ⟨hi,h⟩⟩)
  have bound (f) (hf : f ∈ A) : (D f).card ≤ C := by
    have p := pair v f (fun eq => nv (eq.symm ▸ (mem_inter.mp hf).1))
    rw [count_joint] at p
    exact Nat.cast_le.mp p
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum bound

theorem debit_limit {y : Lists n k t r} (inc : Q ⊆ available V y)
    (near : close J V x z) (hv : v ∈ G \ V)
    (lim : Limit H m V (fringe G V x z) y)
    (long : H*J ≤ m) (ht : t ≤ k)
    {ε : ℝ} (wide : 8*(C:ℝ) ≤ ε*H) (ph : 0 < H) :
    ((adjacent (covered t Q) (sample x z) v).card:ℝ)*C ≤ ε/2 * ((m:ℝ)*b k t/2) := by
  have bound := local_loss inc near hv lim
  have bp : (1:ℝ) ≤ b k t := by exact_mod_cast (Nat.choose_pos ht : 1 ≤ b k t)
  have le : (H:ℝ)*J ≤ m := by exact_mod_cast long
  have pay := mul_le_mul_of_nonneg_left bp (Nat.cast_nonneg (α := ℝ) m)
  let s := (adjacent (covered t Q) (sample x z) v).card
  have le' : H*(s:ℝ) ≤ 2*((m:ℝ)*b k t) := by unfold s; linarith only [bound,le,pay]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr ph : 0 < (H:ℝ))).mp
  have h := mul_le_mul_of_nonneg_right le' (Nat.cast_nonneg (α := ℝ) C)
  have z' := mul_le_mul_of_nonneg_right wide
    (show (0:ℝ) ≤ (m:ℝ)*b k t from by positivity)
  unfold s at h
  linarith only [h,z']

end
end Designs.Repair
