module

public import OrdinaryDesigns.MaskClique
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

theorem degree_inter_bound (K L : Family n j) (e : Face n t) (ht : t ≤ j) :
    degree K e.val + degree L e.val ≤
      (n-t).choose (j-t) + degree (K ∩ L) e.val := by
  have eq := card_union_add_card_inter (K.filter fun T => e.val ⊆ T.val)
    (L.filter fun T => e.val ⊆ T.val)
  have upper := (degree_mono (subset_univ (K ∪ L)) e.val).trans_eq (full_degree e ht)
  unfold degree at upper ⊢
  rw [filter_union] at upper
  have q : (K ∩ L).filter (fun T => e.val ⊆ T.val) =
      (K.filter fun T => e.val ⊆ T.val) ∩ (L.filter fun T => e.val ⊆ T.val) := by
    ext T
    simp only [mem_filter,mem_inter]
    tauto
  rw [q,← eq]
  exact Nat.add_le_add_right upper _

theorem host_loss (host : Host D t R F) (he : e.val ∈ R)
    (lo : t ≤ j) (hi : j ≤ k+t) :
    D * (n-t).choose (j-t) ≤ D * degree (goodSets D t j R F) e.val +
      defect k t * n^(j-t) := by
  apply (host.count e he lo hi).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.mul_le_mul_left (2*lossCost k t) (show j-t ≤ k by omega))
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _))) _

theorem allowed_lower (host : Host D t R F) (he : e.val ∈ R)
    (lo : t ≤ j) (hi : j ≤ k+t) (budget : (defect k t:ℝ) ≤ D*δ)
    (V : Family n t) :
    (degree (legal V (∅ : Family n j)) e.val:ℝ) ≤
      degree (allowedSets D t j R F V) e.val + δ*(n:ℝ)^(j-t) := by
  have l := Nat.mul_le_mul_left D (degree_inter_bound (goodSets D t j R F)
    (legal V ∅) e lo)
  rw [Nat.mul_add,Nat.mul_add] at l
  have cnt := host_loss host he lo hi
  have pay : D * degree (legal V (∅ : Family n j)) e.val ≤
      D * degree (allowedSets D t j R F V) e.val + defect k t * n^(j-t) := by
    unfold allowedSets
    omega
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) host.pos)
  apply le_of_mul_le_mul_left _ dp
  rw [mul_add,← mul_assoc (D:ℝ) δ]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right budget
    (by positivity : 0 ≤ (n:ℝ)^(j-t))))
  exact_mod_cast pay

theorem reference_upper (G V : Family n t) (F : Family n k) :
    legal (G ∩ V) F ⊆ legal V (∅ : Family n k) := by
  intro T m
  exact mem_filter.mpr ⟨mem_univ _,notMem_empty _,fun _ e =>
    (mem_inter.mp ((mem_filter.mp m).2.2 _ e)).2⟩

theorem allowed_estimates (host : Host D t R F)
    (rows : ∀ e : Face n t, e ∈ G ↔ e.val ∈ R) (cnt : Counts V (k+t) a δ)
    (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ) (budget : (defect k t:ℝ) ≤ D*δ)
    (m : e ∈ G ∩ V) :
    |baseRate k t a*(n:ℝ)^(k-t) - degree (legal (G ∩ V) F) e.val| ≤
      (2*δ)*(n:ℝ)^(k-t) ∧
    (baseRate (k+t) t a - 2*δ)*(n:ℝ)^k ≤ degree (allowedSets D t (k+t) R F V) e.val := by
  obtain ⟨g,v⟩ := mem_inter.mp m
  have root := (rows e).mp g
  have hi := host.high.le
  have hn : k+t ≤ n := by have := host.size; omega
  have lo := (reference_count cnt hi (Nat.le_add_right k t) hn ap al dp v)
  have low := allowed_lower host root hi (Nat.le_add_right k t) budget V
  have up := (Nat.cast_le (α := ℝ)).mpr (degree_mono (reference_upper G V F) e.val)
  have down := (Nat.cast_le (α := ℝ)).mpr
    (degree_mono (sets_subset (V := V) host rows) e.val)
  have big := reference_count cnt (Nat.le_add_left t k) le_rfl hn ap al dp v
  have enough := allowed_lower host root (Nat.le_add_left t k) le_rfl budget V
  rw [Nat.add_sub_cancel] at big enough
  have pos := mul_nonneg dp.le (pow_nonneg (Nat.cast_nonneg n) (k-t))
  rw [abs_le] at lo big ⊢
  exact ⟨⟨by linarith only [lo.1,up,pos],by linarith only [lo.2,low,down]⟩,
    by linarith only [enough,big.2]⟩

end
end Designs.Masks
