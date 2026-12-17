module

public import OrdinaryDesigns.TrialTests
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

theorem price_count (ht : t ≤ k) (hn : 1 ≤ n) (small : 8*J*m*w^k ≤ n^t)
    {S : Finset (Tape n m w)} (large : Fintype.card (Tape n m w) ≤ 2*S.card)
    (ne : T.Nonempty) :
    4*(J*n^d k t)^T.card * (univ.filter fun z : S => Can z.val T).card ≤ S.card := by
  have cnt : (univ.filter fun z : S => Can z.val T).card ≤
      (univ.filter fun z : Tape n m w => Can z T).card :=
    card_le_card_of_injOn Subtype.val
      (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
      Subtype.val_injective.injOn
  have a : 8 * (J*n^d k t)^T.card * (m*w^k)^T.card ≤ (n^k)^T.card := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_self_pow (card_pos.mpr ne).ne' 8))).trans
    rw [← mul_pow,← mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ = (8*J*m*w^k)*n^d k t := by ring
      _ ≤ n^t*n^d k t := Nat.mul_le_mul_right _ small
      _ = n^k := by rw [← pow_add,show t+d k t = k by unfold d; omega]
  have v := (Nat.mul_le_mul_left _ cnt).trans (test_count T)
  have b := v.trans (Nat.mul_le_mul_left _ large)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2*(n^k)^T.card from
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hn)))
  apply le_trans _ (Nat.mul_le_mul_right S.card (Nat.mul_le_mul_left 2 a))
  exact (le_of_eq (by ring : 2*(n^k)^T.card * (4*(J*n^d k t)^T.card *
      (univ.filter fun z : S => Can z.val T).card) =
      (8*(J*n^d k t)^T.card) * ((n^k)^T.card *
      (univ.filter fun z : S => Can z.val T).card))).trans
    ((Nat.mul_le_mul_left _ b).trans_eq (by ring))

theorem affordable (ht : t ≤ k) (hn : 1 ≤ n) (small : 8*J*m*w^k ≤ n^t)
    {S : Finset (Tape n m w)} (large : Fintype.card (Tape n m w) ≤ 2*S.card) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧
      Affordable (k := k) t J π (fun z => Can z.val) := by
  have h : 0 < Fintype.card (Tape n m w) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_pos hn
  have pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ => (S.card : ℝ)⁻¹,fun _ => (inv_pos.mpr pos).le,?_,?_⟩
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_inv_cancel₀ pos.ne']
  intro T ne
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
  exact_mod_cast price_count ht hn small large ne

/-- The only law used below is uniform on the good trials. The first
sample may use all of a trial when choosing its approximation. -/
theorem obtain_support {κ M : ℕ} {P : Family n k → Prop}
    (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hn : 2^κ < n) (big : 2^(3*κ*(2*width 1 (M*2*2) 2)) < n)
    (small : 8*cost (3*κ) t (M*2)*m*w^k ≤ n^t)
    {S : Finset (Tape n m w)} (large : Fintype.card (Tape n m w) ≤ 2*S.card)
    (mono : ∀ {X Y}, X ⊆ Y → P X → P Y)
    (one : ∀ z ∈ S, Residual.Reliable t (3*κ) (M*2+1) (PaidBy t Can P z)) :
    Residual.Reliable t κ M P := by
  obtain ⟨π,pos,total,bd⟩ := affordable ht (Nat.zero_lt_of_lt hn) small large
  exact two_samples ht tp mp hn big pos total bd mono (fun z _ => one _ z.property)

end
end Designs.Trials
