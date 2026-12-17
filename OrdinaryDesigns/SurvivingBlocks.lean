module

public import OrdinaryDesigns.MarkedBudget
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

open Pattern Balance Extension
variable {C J : ℕ} {T : Face n k} {B : Family n t} {F : Family n k}

variable {M : ℕ} [NeZero M] {δ v r : ℝ}

theorem keep_rate (h : e ∈ A \ P) (high : (delta t (legal A F):ℝ) ≤ D)
    (raw : c*D ≤ degree (legal A F) e.val) (cp : 0 < c) (_cs : c ≤ 1)
    (save : Enough r false A F e P) (rate : 1-c/4 ≤ r) :
    c/2*D ≤ degree (keptBlocks (legal A F) P) e.val ∧
      (degree (legal A F \ keptBlocks (legal A F) P) e.val:ℝ) ≤ c/4*D := by
  unfold Enough at save
  rw [kept_degree h,offer_star F (mem_sdiff.mp h).1] at save
  let K := legal A F
  let Q := keptBlocks K P
  have size : (degree K e.val:ℝ) ≤ D := (Nat.cast_le.mpr (degree_le_delta K e)).trans high
  have q : Q ⊆ K := filter_subset _ _
  have eq : (degree K e.val:ℝ) = degree Q e.val + (degree (K \ Q) e.val:ℝ) := by
    have h := degree_union (show Disjoint Q (K \ Q) from sdiff_disjoint.symm) e.val
    rw [union_sdiff_of_subset q] at h
    exact_mod_cast h
  have b : (1-c/4)*(degree K e.val:ℝ) ≤ degree Q e.val :=
    (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans save
  have z := mul_le_mul_of_nonneg_left size cp.le
  change c*D ≤ degree K e.val at raw
  change c/2*D ≤ degree Q e.val ∧ (degree (K \ Q) e.val:ℝ) ≤ _
  have pos : 0 ≤ D := (Nat.cast_nonneg _).trans size
  constructor <;> nlinarith only [raw,eq,z,b,mul_nonneg cp.le pos]

structure Before (M : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (A : Family n t) (F : Family n k) (c D : ℝ) : Prop where
  upper : (delta t (legal A F):ℝ) ≤ D
  lower : ∀ e ∈ A, c*D ≤ degree (legal A F) e.val
  detect : Detect M tiles A (legal A F) (c*D)

theorem keep_density (cp : 0 < c) (cs : c ≤ 1)
    (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (dense : Before M tiles A F c D) (cap : RowCap k tiles P)
    (heavy : Heavy M k tiles (c/4) (b k t))
    (save : ∀ e ∈ A, Enough r false A F e P) (rate : 1-c/4 ≤ r) :
    DenseTests M tiles A P (keptBlocks (legal A F) P) (c/2) D := by
  let K := legal A F
  let Q := keptBlocks K P
  have good (e) (h : e ∈ A \ P) := keep_rate h dense.upper
    (dense.lower e (mem_sdiff.mp h).1) cp cs (save _ (mem_sdiff.mp h).1) rate
  have q : Q ⊆ K := filter_subset _ _
  refine ⟨?_,unused K P,cap,?_,fun e h => (good e h).1,?_⟩
  · intro e h
    obtain ⟨T,i,s⟩ := Thin.cover_mem.mp (Thin.cover_le q h)
    exact (mem_filter.mp i).2.2 _ s
  · apply le_trans _ dense.upper
    exact Nat.cast_le.mpr (Finset.sup_le fun e _ => (degree_mono q e.val).trans (degree_le_delta _ _))
  intro f m
  have loss := lost_detection (Q := Q) dense.upper (rep_support m) (fun e h => (good e h).2)
    (light_cap sep sub cover cap heavy m) (by positivity)
  change c/2*D*wt f ≤ (detects Q f).card
  linarith [dense.detect f m]

theorem many_kept (m : Many J A F e)
    (rich : Enough r true A F e P) (cover : (J:ℝ) ≤ C*r) :
    Many C P F e := by
  have sub : ((offers A F e).filter fun T => useful true P e T) ⊆ offers P F e := by
    intro T h
    obtain ⟨z,o⟩ := mem_filter.mp h
    obtain ⟨i,j,s,_⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨i,j,s,o⟩
  unfold Enough at rich
  have z := rich.trans (Nat.cast_le.mpr (card_le_card sub))
  rw [offer_options,offer_options] at z
  apply le_trans m
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right cover (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _))

end
end Designs.Trimming
