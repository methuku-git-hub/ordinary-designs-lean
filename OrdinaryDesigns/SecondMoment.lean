module

public import OrdinaryDesigns.Overlay
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [DecidableEq α]

/-- Group pairs of bad draws by a common image and apply Cauchy–Schwarz. -/
theorem second_moment (A : Finset ι) (bad : ι → α → Prop) (f : ι → α → α) :
    (∑ x, (A.filter fun i => bad i x).card)^2 ≤ Fintype.card α *
    ∑ i ∈ A, ∑ j ∈ A, (univ.filter fun z : α × α =>
      bad i z.1 ∧ bad j z.2 ∧ f i z.1 = f j z.2).card := by
  let U (i : ι) := univ.filter (bad i)
  let W (i : ι) (y : α) := (U i).filter fun x => f i x = y
  let w (y : α) := ∑ i ∈ A, (W i y).card
  have cnt : (∑ x, (A.filter fun i => bad i x).card) = ∑ y, w y := by
    unfold w
    rw [sum_comm (s := univ) (t := A) (f := fun y i => (W i y).card)]
    simp only [card_filter (s := A)]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    exact card_eq_sum_card_fiberwise (f := f i) (fun _ _ => mem_univ _)
  have pair (i j : ι) :
      ∑ y, (W i y).card * (W j y).card = (univ.filter fun z : α × α =>
        bad i z.1 ∧ bad j z.2 ∧ f i z.1 = f j z.2).card := by
    let V := (univ.filter fun z : α × α => bad i z.1 ∧ bad j z.2 ∧ f i z.1 = f j z.2)
    have eq (y : α) : W i y ×ˢ W j y = V.filter fun z => f i z.1 = y := by
      ext z
      simp only [V, W,U,mem_product,mem_filter, mem_univ,true_and]
      exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c,b.trans d.symm⟩,b⟩,
        fun ⟨⟨a,c,h⟩,b⟩ => ⟨⟨a,b⟩,c,h.symm.trans b⟩⟩
    simp only [← card_product,eq]
    exact (card_eq_sum_card_fiberwise (s := V) (t := univ) (f := fun z => f i z.1)
      (fun _ _ => mem_univ _)).symm
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℕ)) w
  simp only [one_mul,one_pow,sum_const,card_univ,Nat.nsmul_eq_mul,mul_one] at cs
  rw [cnt]
  refine cs.trans_eq (congrArg (Fintype.card α * ·) ?_)
  simp only [w,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => pair i j

variable {n k t r D J l : ℕ}

/-- A large intersection absorbs both the number of possible intersections
and the required polynomial factor in the error estimate. -/
theorem spread_factor {j : ℕ} (hr : 0 < r) (hd : 0 < D)
    (large : (2 * (16 * D)^2)^D ≤ J) (heavy : r / D < j) :
    2^r * (8*r*D)^2 * B n k t ^ j ≤ (J * n ^ d k t)^j := by
  have exp : r ≤ D*j := (Nat.div_lt_iff_lt_mul hd |>.mp heavy).le.trans_eq (Nat.mul_comm j D)
  have le : 8*r*D ≤ (16*D)^r := by
    calc
      _ ≤ 8 * 2^r * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2^r * (8*D) := by ring
      _ ≤ 2^r * (8*D)^r := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      _ = _ := by rw [← mul_pow]; ring
  have coeff : 2^r * (8*r*D)^2 ≤ J^j := by
    calc
      _ ≤ 2^r * ((16*D)^r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
      _ = (2 * (16 * D)^2)^r := by rw [mul_pow 2 _ r, ← pow_mul, ← pow_mul, Nat.mul_comm r]
      _ ≤ (2 * (16 * D)^2)^(D*j) := Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hd))) exp
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left large _
  rw [mul_pow J]
  exact Nat.mul_le_mul coeff (Nat.pow_le_pow_left
    ((Nat.choose_le_pow (n-t) (d k t)).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)) _)

end
end Designs.Sampling
