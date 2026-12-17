module

public import OrdinaryDesigns.Fractional
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}


/-- One auxiliary acceptance bit per list entry. -/
abbrev Bits (n t m : ℕ) := Face n t → Fin m → Bool

def atom (t : ℕ) (w : Face n k → ℝ) (T : Face n k) (v : Bool) : ℝ :=
  if v then w T/2 else 1/(B n k t : ℝ) - w T/2

def mass (w : Face n k → ℝ) (x : Lists n k t m) (z : Bits n t m) : ℝ :=
  ∏ e, ∏ j, atom t w (x e j).val (z e j)

def sample (x : Lists n k t m) (z : Bits n t m) :=
  univ.biUnion fun e => (univ.filter (fun j => z e j = true)).image fun j => (x e j).val

theorem subset_seen (x : Lists n k t m) (z : Bits n t m) : sample x z ⊆ seen x := by
  intro T h
  obtain ⟨e,he,j,hj,rfl⟩ := show ∃ e ∈ univ, ∃ j, z e j = true ∧ (x e j).val = T by
    obtain ⟨e,he,h'⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    exact ⟨e,he,j,(mem_filter.mp hj).2,rfl⟩
  exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

theorem positive (law : Balanced G F w) (T : Face n k) (v : Bool) : 0 ≤ atom t w T v := by
  by_cases h : T ∈ legal G F
  · obtain ⟨a,b⟩ := law.bounds T h
    have p := (show (0 : ℝ) ≤ 1/(2*(B n k t : ℝ)) by positivity).trans a
    cases v
    · simp only [atom,Bool.false_eq_true,ite_false]
      rw [show (2:ℝ) / B n k t = 1 / B n k t + 1 / B n k t by
        rw [← add_div,one_add_one_eq_two]] at b
      linarith
    exact div_nonneg p (by norm_num)
  cases v <;> simp [atom,law.support _ h]

theorem mass_nonneg (law : Balanced G F w) (x : Lists n k t m) (z : Bits n t m) :
    0 ≤ mass w x z :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => positive law _ _

theorem legal_sample (law : Balanced G F w) {x : Lists n k t m} {z : Bits n t m}
    (pos : 0 < mass w x z) : sample x z ⊆ legal G F := by
  intro T h
  obtain ⟨e,he,h'⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
  by_contra no
  apply pos.ne'
  unfold mass
  apply prod_eq_zero he
  apply prod_eq_zero (mem_univ j)
  simp [atom,(mem_filter.mp hj).2,law.support _ no]

theorem atom_total (t : ℕ) (w : Face n k → ℝ) (T : Face n k) :
    (∑ v, atom t w T v) = (B n k t : ℝ)⁻¹ := by
  simp [atom,one_div]

/-- Forgetting all the bits gives exactly uniform sampling with replacement. -/
theorem marginal (ht : t ≤ k) (w : Face n k → ℝ) (x : Lists n k t m) :
    ∑ z, mass w x z = (Fintype.card (Lists n k t m) : ℝ)⁻¹ := by
  have eq (e : Face n t) : Fintype.card (Candidate k e) = B n k t :=
    (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
  unfold mass
  rw [← Fintype.prod_sum (fun e (a : Fin m → Bool) => ∏ j, atom t w (x e j).val (a j))]
  have inner (e : Face n t) :
      (∑ a : Fin m → Bool, ∏ j, atom t w (x e j).val (a j)) = ((B n k t : ℝ)⁻¹)^m := by
    rw [← Fintype.prod_sum (fun j v => atom t w (x e j).val v)]
    simp only [atom_total,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.card_pi]
  simp only [inner,Fintype.card_fun,eq,Fintype.card_fin,prod_const,card_univ,
    Nat.cast_pow,inv_pow]

end
end Designs.Thin
