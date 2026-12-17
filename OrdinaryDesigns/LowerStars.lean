module

public import OrdinaryDesigns.TileConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

open Signed
variable {m h : ℕ} {H Y : Finset (Fin n)} {T : Family n t}

open Filter Topology

def lower (n t : ℕ) := (univ : Finset (Finset (Fin n))).filter fun s => s.card < t
def starRows (A : Family n t) (s : Finset (Fin n)) := A.filter fun e => s ⊆ e.val
def reference (t : ℕ) (α : ℝ) (s : Finset (Fin n)) := α * n^(t-s.card)

theorem lower_count (hn : 1 ≤ n) : (lower n t).card ≤ t*n^t := by
  let B (j : ℕ) := (univ : Family n j).image Subtype.val
  have sub : lower n t ⊆ (range t).biUnion B := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (mem_filter.mp hs).2,
      mem_image.mpr ⟨⟨s,rfl⟩,mem_univ _,rfl⟩⟩
  have each (j) (hj : j ∈ range t) : (B j).card ≤ n^t := by
    apply card_image_le.trans
    rw [card_univ,face_count]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn (mem_range.mp hj).le)
  apply ((card_le_card sub).trans card_biUnion_le).trans
  simpa only [sum_const,Nat.nsmul_eq_mul,card_range] using sum_le_sum each

theorem lower_limit (t : ℕ) {b α : ℝ} (bp : 0 < b) (ap : 0 < α) :
    ∀ᶠ n : ℕ in atTop, exp (∑ s ∈ lower n t, exp (-(b*reference t α s))) < 2 := by
  have l := ((poly_exp t (mul_pos bp ap)).const_mul (t:ℝ)).rexp
  rw [mul_zero,exp_zero] at l
  filter_upwards [eventually_ge_atTop 1,l.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with n hn bnd
  refine lt_of_le_of_lt (exp_le_exp.mpr ?_) bnd
  have each (s) (h : s ∈ lower n t) :
      exp (-(b*reference t α s)) ≤ exp (-(b*α*n)) := by
    rw [exp_le_exp,neg_le_neg_iff,mul_assoc,reference]
    apply mul_le_mul_of_nonneg_left _ bp.le
    apply mul_le_mul_of_nonneg_left _ ap.le
    have lt := (mem_filter.mp h).2
    exact_mod_cast Nat.le_self_pow (by omega : t-s.card ≠ 0) n
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lower_count hn) (exp_pos _).le

def Sparse (M k : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (A : Family n t) (α L : ℝ) :=
  Short M k tiles A (lower n t) (starRows A) (reference t α) L

def Closed (A : Family n t) (α L C₀ : ℝ) :=
  Closure A (lower n t) (starRows A) (reference t α) L C₀

def StarBound (A : Family n t) (α : ℝ) :=
  ∀ i ∈ lower n t, ((starRows A i).card : ℝ) ≤ 2 * reference t α i

end
end Designs.Fourier
