module

public import OrdinaryDesigns.MinimalChoices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

open Link Reserve

variable {j N : ℕ} {δ : ℝ}

theorem Heavy.layer_cost (heavy : Heavy G D U a) (ap : 0 < a) (al : a ≤ 1)
    (I : Site n) (j : ℕ) :
    (degree (layer j (minimal U)) I:ℝ) * (a*n^(t-j)) ≤
      2*t.factorial * (2^t * mass (charged G a) (starRows D I)) := by
  let F := starRows (layer j (minimal U)) I
  let P := F.image Subtype.val
  have eq : P.card = degree (layer j (minimal U)) I :=
    card_image_of_injective _ Subtype.val_injective
  have p := fun e => (weights G ap al e).1
  have pay (S) (m : S ∈ P) :
      a*n^(t-j) ≤ 2*t.factorial * mass (charged G a) (starRows (starRows D I) S) := by
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    obtain ⟨l,d⟩ := mem_filter.mp h
    have q := heavy e.val (min_subset (mem_filter.mp l).2)
    rw [reference,e.property] at q
    rw [double_star,union_eq_left.mpr d]
    exact q
  have c := sum_le_sum pay
  rw [sum_const,nsmul_eq_mul,eq,← mul_sum] at c
  exact c.trans (mul_le_mul_of_nonneg_left (sum_stars p _ _) (by positivity))

def starPrice (t : ℕ) : ℝ := 2*t.factorial*2^t

theorem starPrice_pos (t : ℕ) : 0 < starPrice t := by
  have h : (0:ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold starPrice; positivity

theorem Heavy.degree_bound (heavy : Heavy G D U a) (light : Light G D U a ε)
    (ap : 0 < a) (al : a ≤ 1) (np : 1 ≤ n) (small : N * starPrice t * ε ≤ 1)
    (jp : 1 ≤ j) (jt : j ≤ t) (I : Face n (j-1)) :
    N * degree (layer j (minimal U)) I.val ≤ n := by
  rcases (starRows (layer j (minimal U)) I.val).eq_empty_or_nonempty with q|m
  · rw [← star_degree,q,card_empty,mul_zero]; exact Nat.zero_le _
  have l : I.val.card < t := by rw [I.property]; omega
  have y := light _ l (min_root I jp m)
  have q := (heavy.layer_cost ap al I.val j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by positivity)) (by positivity))
  rw [reference,I.property,show t-(j-1) = t-j+1 by omega,pow_succ] at q
  have z : (0:ℝ) < n := Nat.cast_pos.mpr np
  have b : (N:ℝ)*degree (layer j (minimal U)) I.val ≤ n := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < a*n^(t-j))).mp
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg N : (0:ℝ) ≤ _)).trans
    unfold starPrice at small
    linarith only [mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ) ≤ n*(a*n^(t-j)))]
  exact_mod_cast b

theorem Heavy.delta_bound (heavy : Heavy G D U a) (light : Light G D U a ε)
    (ap : 0 < a) (al : a ≤ 1) (np : 1 ≤ n) (small : N * starPrice t * ε ≤ 1)
    (jp : 1 ≤ j) (jt : j ≤ t) :
    N * delta (j-1) (layer j (minimal U)) ≤ n := by
  rcases (univ : Family n (j-1)).eq_empty_or_nonempty with q|m
  · rw [delta,q,sup_empty,Nat.bot_eq_zero,mul_zero]; exact Nat.zero_le _
  obtain ⟨I,_,eq⟩ := exists_mem_eq_sup _ m (fun I => degree (layer j (minimal U)) I.val)
  rw [delta,eq]
  exact heavy.degree_bound light ap al np small jp jt I

end
end Designs.Prune
