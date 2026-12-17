module

public import OrdinaryDesigns.MaskHostLoss
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable {H : Family n (k+t)} {ξ : ℝ} {Y : Face n (k+t)}

open Pattern Residual
variable {V Z : Family n t} {R : Finset (Finset (Fin n))} {D E : ℕ}

theorem make_templates (ht : t < k) (hn : 2*(k+t) ≤ n)
    (hD : 2 ≤ D) (dense : Dense D G) (sparse : D^(k-t+1)*delta t F ≤ Designs.B n k t)
    (cnt : Counts V (k+t) a δ) (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ)
    (budget : (defect k t:ℝ) ≤ D*δ) (xp : 0 < ξ) (cp : 0 < c)
    (xl : 2*δ ≤ ξ) (cl : c+2*δ ≤ baseRate (k+t) t a) :
    ∃ H, Templates (G ∩ V) F H (baseRate k t a) c ξ := by
  obtain ⟨R,_,down,rows,ext⟩ := dense
  have host : Host D t R F := ⟨ht,hD,hn,fun _ m => (down _ m).2,ext,sparse⟩
  refine ⟨allowedSets D t (k+t) R F V,ht.le,by omega,base_pos _ _ ap,cp,xp,
    fun _ m B b => inside_sets host rows m B b,?_,?_⟩
  · intro e m
    exact (mul_le_mul_of_nonneg_right (by linarith : c ≤ baseRate (k+t) t a - 2*δ)
      (pow_nonneg (Nat.cast_nonneg n) _)).trans
      (allowed_estimates host rows cnt ap al dp budget m).2
  intro e m
  exact (allowed_estimates host rows cnt ap al dp budget m).1.trans
    (mul_le_mul_of_nonneg_right xl (by positivity))

theorem host_degree (hD : 2 ≤ D)
    (dense : Dense (2*D^(k-t+1)) G) (sparse : 2*D^(k-t+1)*delta t F ≤ Designs.B n k t)
    (tp : 1 ≤ t) (small : (delta (t-1) Z:ℝ) ≤ (1/(2*(D:ℝ)))*n) :
    Dense D (G \ Z) ∧ D^(k-t+1)*delta t F ≤ Designs.B n k t := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have a : D ≤ D^(k-t+1) := Nat.le_self_pow (by omega) _
  have b : 2*D*delta (t-1) Z ≤ n := by
    have q := mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ 2*D)
    rw [← mul_assoc,mul_one_div_cancel (by positivity),one_mul] at q
    exact_mod_cast q
  exact ⟨Reserve.dense_remove tp (Repair.weaken (Nat.mul_le_mul_left _ a) dense) b,
    (Nat.mul_le_mul_right _ (by omega : D^(k-t+1) ≤ 2*D^(k-t+1))).trans sparse⟩

theorem parameters (k t : ℕ) (ap : 0 < a) :
    ∃ (c ξ δ : ℝ) (D : ℕ), 0 < c ∧ 0 < ξ ∧ 0 < δ ∧ 2 ≤ D ∧
      magnitude k t c ξ ≤ 1 ∧ 2*δ ≤ ξ ∧ c+2*δ ≤ baseRate (k+t) t a ∧
      (defect k t:ℝ) ≤ D*δ := by
  let c := baseRate (k+t) t a/2
  have cp : 0 < c := half_pos (base_pos _ _ ap)
  obtain ⟨ξ,xp,small⟩ := small_shift k t cp
  let δ := min (ξ/2) (c/2)
  have dp : 0 < δ := lt_min (half_pos xp) (half_pos cp)
  obtain ⟨D,d⟩ := exists_nat_gt ((defect k t:ℝ)/δ)
  refine ⟨c,ξ,δ,D+2,cp,xp,dp,by omega,small,?_,?_,?_⟩
  · linarith [show δ ≤ ξ/2 from min_le_left _ _]
  · have h : δ ≤ c/2 := min_le_right _ _
    unfold c at *
    linarith only [h]
  exact (div_le_iff₀ dp).mp (d.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))

end
end Designs.Masks
