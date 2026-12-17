module

public import OrdinaryDesigns.MaskFractional
public import OrdinaryDesigns.MaskReduction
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

def baseRate (j t : ℕ) (a : ℝ) := a^(j.choose t-1) / ((j-t).factorial:ℝ)

theorem base_pos (j t : ℕ) (ap : 0 < a) : 0 < baseRate j t a :=
  div_pos (pow_pos ap _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem base_le (j t : ℕ) (ap : 0 < a) (al : a ≤ 1) : baseRate j t a ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _) : (0:ℝ) < (j-t).factorial)).mpr
    ((pow_le_one₀ ap.le al).trans (by exact_mod_cast Nat.factorial_pos (j-t)))

theorem reference_count (cnt : Counts V (k+t) a δ) (ht : t ≤ j) (le : j ≤ k+t)
    (hn : k+t ≤ n) (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) (m : e ∈ V) :
    |baseRate j t a*(n:ℝ)^(j-t) - degree (legal V (∅ : Family n j)) e.val| ≤
      δ*(n:ℝ)^(j-t) := by
  obtain ⟨l,h⟩ := cnt.cliques (e.property.trans_le ht) le (le.trans hn)
  rw [e.property,Pattern.scale,Nat.choose_self] at l h
  rw [row_blocks m]
  have fp : (0:ℝ) < (j-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have eq : baseRate j t a*(n:ℝ)^(j-t)*((j-t).factorial:ℝ) =
      a^(j.choose t-1)*(n:ℝ)^(j-t) := by
    rw [baseRate,mul_right_comm,div_mul_cancel₀ _ fp.ne']
  have cost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (base_le j t ap al) dp.le) (pow_nonneg (Nat.cast_nonneg n) (j-t))
  have bound : |baseRate j t a*(n:ℝ)^(j-t) - (completions V j e.val).card| ≤
      δ*baseRate j t a*(n:ℝ)^(j-t) := by
    apply le_of_mul_le_mul_right _ fp
    rw [← abs_of_pos fp,← abs_mul,abs_of_pos fp,sub_mul,eq,
      mul_assoc δ,mul_assoc δ,eq,abs_le]
    constructor <;> linarith only [l,h]
  exact bound.trans (by simpa only [mul_one] using cost)

def allowedSets (D t j : ℕ) (R : Finset (Finset (Fin n))) (F : Family n k) (V : Family n t) :=
  goodSets D t j R F ∩ legal V (∅ : Family n j)

theorem inside_sets (host : Host D t R F)
    (rows : ∀ e : Face n t, e ∈ G ↔ e.val ∈ R)
    (m : Y ∈ allowedSets D t (k+t) R F V) (B : Face n k) (sub : B.val ⊆ Y.val) :
    B ∈ legal (G ∩ V) F := by
  obtain ⟨a,b⟩ := mem_inter.mp m
  obtain ⟨_,out,g⟩ := mem_filter.mp (host.valid rows (mem_filter.mp a).2 B sub)
  exact mem_filter.mpr ⟨mem_univ _,out,fun _ l => mem_inter.mpr
    ⟨g _ l,(mem_filter.mp b).2.2 _ (l.trans sub)⟩⟩

theorem sets_subset (host : Host D t R F)
    (rows : ∀ e : Face n t, e ∈ G ↔ e.val ∈ R) :
    allowedSets D t k R F V ⊆ legal (G ∩ V) F := by
  intro T m
  obtain ⟨a,b⟩ := mem_inter.mp m
  obtain ⟨_,out,g⟩ := mem_filter.mp (host.valid rows (mem_filter.mp a).2 T (Subset.refl _))
  exact mem_filter.mpr ⟨mem_univ _,out,fun _ l => mem_inter.mpr
    ⟨g _ l,(mem_filter.mp b).2.2 _ l⟩⟩

end
end Designs.Masks
