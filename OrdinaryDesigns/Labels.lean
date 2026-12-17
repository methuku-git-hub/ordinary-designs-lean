module

public import OrdinaryDesigns.VisitTail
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

abbrev Label (n t m : ℕ) := Face n t × Fin m

def block (x : Lists n k t m) (i : Label n t m) := (x i.1 i.2).val

def live (z : Bits n t m) := univ.filter fun i : Label n t m => z i.1 i.2 = true

variable {x : Lists n k t m} {z : Bits n t m}

theorem block_mem {i : Label n t m} (hi : i ∈ live z) :
    block x i ∈ sample x z :=
  mem_biUnion.mpr ⟨i.1,mem_univ _,mem_image.mpr ⟨i.2,
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩⟩

theorem sample_eq (x : Lists n k t m) (z : Bits n t m) : sample x z = (live z).image (block x) := by
  ext T
  constructor
  · intro h
    obtain ⟨e,_,hh⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨(e,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact block_mem hi

theorem score_count (p : Face n k → Prop) [DecidablePred p] (x : Lists n k t m)
    (z : Bits n t m) :
    score (fun T => if p T then 1 else 0) x z =
      (((live z).filter fun i => p (block x i)).card:ℝ) := by
  rw [live,filter_filter,← sum_boole,← univ_product_univ,sum_product]
  unfold score
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  simp only [block]
  cases z e j <;> simp

variable {ι : Type} {E : Finset ι} {B' : ι → Face n k}

def star (E : Finset ι) (B' : ι → Face n k) (v : Face n t) :=
  E.filter fun i => v.val ⊆ (B' i).val

def joint (E : Finset ι) (B' : ι → Face n k) (v f : Face n t) :=
  (star E B' v).filter fun i => f.val ⊆ (B' i).val

def remove (E : Finset ι) (B' : ι → Face n k) (U : Family n t) :=
  E.filter fun i => ∀ f ∈ U, ¬f.val ⊆ (B' i).val

theorem count_star (x : Lists n k t m) (z : Bits n t m) (v : Face n t) :
    Thin.count x z v = ((star (live z) (block x) v).card : ℝ) :=
  score_count (fun T => v.val ⊆ T.val) x z

theorem count_joint (x : Lists n k t m) (z : Bits n t m) (v f : Face n t) :
    pairCount x z v f = ((joint (live z) (block x) v f).card : ℝ) := by
  unfold pairCount hit
  rw [score_count,joint,star,filter_filter]
  simp only [pair,mem_filter,mem_univ,true_and]

theorem star_image (x : Lists n k t m) (z : Bits n t m) (v : Face n t) :
    Draw.star (sample x z) v = (star (live z) (block x) v).image (block x) := by
  rw [sample_eq,Draw.star,filter_image]; rfl

end
end Designs.Repair
