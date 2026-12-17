module

public import OrdinaryDesigns.LossDegrees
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

variable {ι : Type} {E : Finset ι} {p : ι → Face n k}
    {C J H Y : ℕ} {X : Family n k} {D ε a : ℝ}

/-- The finite deterministic input to the matching step of §8.3.
Labels are distinct, but two labels may name the same block. -/
structure Regular (C : ℕ) (ε D : ℝ) (G : Family n t) (F X : Family n k)
    (E : Finset ι) (p : ι → Face n k) : Prop where
  good : ∀ i ∈ E, p i ∈ legal G F
  present : ∀ i ∈ E, p i ∈ X
  low : ∀ v ∈ G, (1-ε)*D ≤ (star E p v).card
  high : ∀ v ∈ G, ((star E p v).card:ℝ) ≤ (1+ε)*D
  pairs : ∀ v f : Face n t, v ≠ f → (joint E p v f).card ≤ C

def MatchLaw (k t : ℕ) :=
  ∀ C Y : ℕ, 1 ≤ Y → ∃ ε D₀ : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : Family n t) (F X : Family n k),
    ∀ (ι : Type) (E : Finset ι) (p : ι → Face n k) (D : ℝ),
      D₀ ≤ D → Regular C ε D G F X E p → Leftovers Y G F X

theorem removed_good {i : ι} (ok : ∀ j ∈ E, p j ∈ legal G F)
    (hi : i ∈ remove E p W) : p i ∈ legal (G \ W) F := by
  obtain ⟨he,h⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := (mem_filter.mp (ok i he)).2
  exact mem_filter.mpr ⟨mem_univ _,h1,fun e sub =>
    mem_sdiff.mpr ⟨h2 e sub,fun hw => h e hw sub⟩⟩

theorem scale_tolerance (pos : 0 < ε) : ∃ a : ℝ, 0 < a ∧ exp a ≤ 1+ε ∧
    1-ε/2 ≤ exp (-a) := by
  refine ⟨log (1+ε/2), log_pos (by linarith),?_,?_⟩
  · rw [exp_log (by positivity)]; linarith
  have h := add_one_le_exp (-log (1+ε/2))
  have u := log_le_sub_one_of_pos (show 0 < 1+ε/2 by positivity)
  linarith

theorem regular_after {x : Lists n k t m} {z : Bits n t m} {y : Lists n k t r}
    (ht : t ≤ k) (pa : 0 < a) (up : exp a ≤ 1+ε) (down : 1-ε/2 ≤ exp (-a))
    (ph : 0 < H) (wide : 8*(C:ℝ) ≤ ε*H) (long : H*J ≤ m)
    (ok : sample x z ⊆ legal G F) (inc : sample x z ⊆ X)
    (control : Control G L C J a x z)
    (served : atypical G a x z ⊆ covered t Q) (use : Q ⊆ available (atypical G a x z) y)
    (lim : Limit H m (atypical G a x z) (fringe G (atypical G a x z) x z) y) :
    Regular C ε ((m:ℝ)*b k t/2) (G \ covered t Q) F X
      (remove (live z) (block x) (covered t Q)) (block x) := by
  have sub : G \ covered t Q ⊆ G \ atypical G a x z :=
    sdiff_subset_sdiff (Subset.refl _) served
  have d : (0:ℝ) ≤ (m:ℝ)*b k t/2 := by positivity
  refine ⟨fun _ hi => removed_good (fun _ hj => ok (block_mem hj)) hi,
    fun _ hi => inc (block_mem (mem_filter.mp hi).1),?_,?_,?_⟩
  · intro v hv
    obtain ⟨h,no⟩ := mem_sdiff.mp (sub hv)
    have lo := (mul_le_mul_of_nonneg_right down d).trans (typical pa h no).1.le
    have le := loss_count control.pairs (mem_sdiff.mp hv).2
    have pay := debit_limit use control.neighbors (sub hv) lim long ht wide ph
    rw [count_star] at lo
    have bound := Nat.cast_le (α := ℝ) |>.mpr le
    rw [Nat.cast_add,Nat.cast_mul] at bound
    linarith only [lo,bound,pay]
  · intro v hv
    obtain ⟨h,no⟩ := mem_sdiff.mp (sub hv)
    have hi := (typical pa h no).2.le.trans (mul_le_mul_of_nonneg_right up d)
    rw [count_star] at hi
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans hi
  intro v f ne
  have b := control.pairs v f ne
  rw [count_joint,Nat.cast_le] at b
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _)))).trans b

end
end Designs.Repair
