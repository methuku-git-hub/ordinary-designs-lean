module

public import OrdinaryDesigns.ThirdSample
public import OrdinaryDesigns.StableDetection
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

open Reserve Residual Balance Link Extension Fourier Filter Trimming
variable {D C h E : ℕ} {G A : Family n t} {F : Family n k}
  {tiles : Finset (Family n t)} {α c C₀ β ξ x : ℝ}

theorem ban_extensions {e : Face n t}
    (abundant : Many (k := k) J A ∅ e) (few : 2*J*delta t F ≤ B n k t) :
    Many (2*J) A F e := by
  have le : (options A (∅ : Family n k) e \ options A F e).card ≤ delta t F := by
    apply le_trans _ (degree_le_delta F e)
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro T m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    refine mem_filter.mpr ⟨?_,T.property⟩
    exact by_contra fun h => v (mem_filter.mpr ⟨mem_univ _,h,(mem_filter.mp u).2.2⟩)
  have a : (options A (∅ : Family n k) e).card ≤ (options A F e).card + delta t F := by
    have b := (le_card_sdiff _ _).trans le
    omega
  have top : B n k t ≤ n^d k t :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have b := abundant.trans (Nat.mul_le_mul_left _ a)
  unfold Many
  rw [Nat.mul_add] at b
  rw [Nat.mul_assoc] at few ⊢
  omega

theorem ban_tests {M : ℕ} [NeZero M] (raw : Before M tiles A (∅ : Family n k) c x)
    (small : (delta t F:ℝ) ≤ c/2*x) : Before M tiles A F (c/2) x := by
  let K := legal A (∅ : Family n k)
  let Q := legal A F
  have sub : Q ⊆ K := fun T h =>
    mem_filter.mpr ⟨mem_univ _,notMem_empty _,(mem_filter.mp h).2.2⟩
  have loss : K \ Q ⊆ F := by
    intro T h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    exact by_contra fun b => v (mem_filter.mpr ⟨mem_univ _,b,(mem_filter.mp u).2.2⟩)
  have b (e : Face n t) : degree (K \ Q) e.val ≤ delta t F :=
    (degree_mono loss _).trans (degree_le_delta F e)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ raw.upper
    exact Nat.cast_le.mpr (Finset.sup_le fun e _ => (degree_mono sub e.val).trans
      (degree_le_delta _ _))
  · intro e h
    have eq := degree_union (show Disjoint Q (K \ Q) from sdiff_disjoint.symm) e.val
    rw [union_sdiff_of_subset sub] at eq
    have v : (degree K e.val:ℝ) ≤ degree Q e.val + (delta t F:ℝ) := by
      exact_mod_cast eq.trans_le (Nat.add_le_add_left (b e) _)
    have p : c*x ≤ degree K e.val := raw.lower _ h
    change c/2*x ≤ (degree Q e.val : ℝ)
    linarith
  intro f m
  exact long_detection (fun e _ => b e) (by linarith) (raw.detect _ m)

end
end Designs.Trials
