module

public import OrdinaryDesigns.StableStars
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

/-- Loss at a surviving row when the set of deleted rows has small
maximum degree in codimension one. -/
theorem lost_legal (ht : t < k) (hn : 2*k ≤ n) (xp : 0 < ξ)
    (few : (delta (t-1) (A \ V) : ℝ) ≤ ξ*n) (F : Family n k) :
    ∃ r : ℕ, (r:ℝ) ≤ 2^k*(2*k:ℝ)*ξ*B n k t ∧
      ∀ e ∈ V, degree (legal A F \ legal V F) e.val ≤ r := by
  have sub : legal A F \ legal V F ⊆ touching k (A \ V) := by
    intro T h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨_,out,live⟩ := mem_filter.mp a
    by_contra no
    apply b
    refine mem_filter.mpr ⟨mem_univ _,out,fun e s => ?_⟩
    by_contra absent
    exact no (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨live e s,absent⟩,mem_filter.mpr ⟨mem_univ _,s⟩⟩)
  let r := (n-t).choose (k-1-t)
  obtain ⟨S,_,u⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by simp; omega)
  have high := Request.shadow_bound ht hn (⟨S,u⟩ : Face n t)
  rw [full_degree _ (by omega)] at high
  have bound : (r:ℝ)*n ≤ (B n k t:ℝ)*(2*k) := by exact_mod_cast high
  refine ⟨r*(2^k*delta (t-1) (A \ V)),?_,?_⟩
  · push_cast
    calc
      _ ≤ (r:ℝ)*(2^k*(ξ*n)) := by gcongr
      _ = 2^k*ξ*(r*n) := by ring
      _ ≤ 2^k*ξ*(B n k t*(2*k:ℝ)) := by gcongr
      _ = _ := by ring
  intro e h
  have z := Repair.foreign k (show e ∉ A \ V from fun j => (mem_sdiff.mp j).2 h)
  rw [full_degree _ (by omega)] at z
  exact (degree_mono sub _).trans z

theorem stable_detection {β : ℝ} (ht : t < k) (hn : 2*k ≤ n)
    (xp : 0 < ξ) (cp : 0 < c) (bp : 0 < β) (small : 2*2^k*(2*k:ℝ)*ξ ≤ c*β)
    (size : β*B n k t ≤ D)
    (det : Detect (modulus k) tiles A (legal A F) (c*D)) (lp : 0 < L)
    (short : Sparse (modulus k) k tiles A α L)
    (cl : Closed A α (3*L) C₀) (count : StarBound A α) :
    Trials.StableChecks k tiles A α ξ C₀ := by
  refine ⟨count,?_⟩
  intro S V ret few
  obtain ⟨r,b,loss⟩ := lost_legal ht hn xp few F
  have pos : 0 < (B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by unfold d; omega))
  have dp := (mul_pos bp pos).trans_le size
  have pay : 2*(r:ℝ) ≤ c*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left size cp.le)
    linarith only [b,mul_le_mul_of_nonneg_right small pos.le]
  refine ⟨3*L,by positivity,stable_stars ret ?_ ?_ loss (mul_pos cp dp) pay det lp short cl⟩
  all_goals
    intro e h
    obtain ⟨T,m,i⟩ := Thin.cover_mem.mp h
    exact (mem_filter.mp m).2.2 _ i

end
end Designs.Fourier
