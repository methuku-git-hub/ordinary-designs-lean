module

public import OrdinaryDesigns.RecordCount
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

theorem group_bound (M : ℕ) [NeZero M] (ht : t ≤ k) (ys : Y ⊆ H)
    (yc : Y.card = k-t) (x : ℝ) :
    ∑ f ∈ localWords M k (tile t H), exp (-x * (meet Y f).card) ≤
      exp (((H.card.choose t * M : ℕ) : ℝ) * exp (-x)) - 1 := by
  let B := tile t H ×ˢ (univ : Finset (ZMod M))
  have eq : B.card = H.card.choose t*M := by
    rw [card_product,card_univ,tile_size,ZMod.card]
  rw [← eq]
  apply le_trans _ (subset_exp B x)
  apply sum_le_sum_of_injOn (record Y)
  · intro f hf g hg e
    exact record_inj ht ys yc (mem_code.mp (mem_filter.mp hf).1)
      (mem_code.mp (mem_filter.mp hg).1) e
  · intro V hv
    obtain ⟨f,a,rfl⟩ := mem_image.mp hv
    exact record_mem ht ys yc a
  · intro f _
    rw [record_size]
  exact fun _ _ _ => (exp_pos _).le

/-- Weight the records directly. Recording the nonzero entries meeting
one d-set suffices, and at least one group meets at most t/m of them. -/
theorem tile_bound (M : ℕ) [NeZero M] (ht : t ≤ k) (mp : 1 ≤ m)
    (size : m*(k-t) ≤ H.card) {x : ℝ} (xp : 0 ≤ x) (a : x*t ≤ l*m) :
    ∑ f ∈ localWords M k (tile t H), activity l f ≤
      m*(2*(exp (((H.card.choose t * M : ℕ) : ℝ) * exp (-x)) - 1)) := by
  obtain ⟨y,good,sep⟩ := groups size
  have one (f : Word n t M) (_ : f ∈ localWords M k (tile t H)) :
      activity l f ≤ ∑ i, 2*exp (-x * (meet (y i) f).card) := by
    obtain ⟨i,h⟩ := light_group mp sep f
    apply le_trans _ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
    unfold activity
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp,neg_mul,neg_le_neg_iff]
    have b : (m:ℝ) * (meet (y i) f).card ≤ (t:ℝ)*wt f := by exact_mod_cast h
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr mp : (0:ℝ) < m)).mp
    calc
      _ = x*(m*(meet (y i) f).card) := by ring
      _ ≤ x*(t*wt f) := mul_le_mul_of_nonneg_left b xp
      _ = x*t*wt f := by ring
      _ ≤ l*m*wt f := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
      _ = _ := by ring
  apply (sum_le_sum one).trans
  rw [sum_comm]
  have each (i : Fin m) (_ : i ∈ univ) :=
    mul_le_mul_of_nonneg_left (group_bound M ht (good i).1 (good i).2 x)
      (by norm_num : (0 : ℝ) ≤ 2)
  have b := sum_le_sum each
  simp only [mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at b
  exact b

/-- Each disjoint group must meet a nonzero row of a nonzero local word. -/
theorem min_weight (ht : t ≤ k) (mp : 1 ≤ m) (size : m*(k-t) ≤ H.card)
    (a : f ∈ localWords M k (tile t H)) : m ≤ t*wt f := by
  obtain ⟨y,good,sep⟩ := groups size
  obtain ⟨i,b⟩ := light_group mp sep f
  have h := (mem_filter.mp (record_mem ht (good i).1 (good i).2 a)).2
  have p := card_pos.mpr h
  rw [record_size] at p
  exact (Nat.le_mul_of_pos_right _ p).trans b

end
end Designs.Fourier
