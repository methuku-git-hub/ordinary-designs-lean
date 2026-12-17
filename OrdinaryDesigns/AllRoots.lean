module

public import OrdinaryDesigns.RootExposure
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

variable {t h b : ℕ} {H : α → Finset (Fin n)} {G : Family n t}
  {U Y : Finset (Fin n)} {S : Finset (Finset (Fin n))} {x : Fin n} {u ρ : ℝ}

def Uniform (G : Family n t) (b : ℕ) (s δ : ℝ) :=
  ∀ U : Finset (Fin n), U.card ≤ b →
    ∀ S, valid t U S → Accurate G U S s δ

def complexity (b h : ℕ) : ℝ := 2^b + 2*h

theorem complexity_pos (b h : ℕ) : 0 < complexity b h := by
  unfold complexity
  positivity

def error (b n : ℕ) (a : ℝ) :=
  ((b:ℝ)+1)*2^(2^b:ℕ)*2*((n:ℝ)^(b+1) * exp (-(a*n)))

theorem regular_all (reg : Regular A H t h p s ρ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (sp : 0 ≤ s) (ss : s ≤ 1) (rp : 0 ≤ ρ)
    (hn : 2*b < n) (pair : ((2:ℝ)^b)^2*ρ ≤ δ)
    (up : 0 < u) (one : complexity b h*u ≤ 1) (budget : 2*complexity b h^2*u ≤ δ) :
    pr A p (fun X => ¬Uniform (sample t H X) b s δ) ≤ error b n (u*δ/2) := by
  let test (U : Finset (Fin n)) := U.powerset.powerset.filter (valid t U)
  let fail (U : Finset (Fin n)) (X : Finset α) :=
    ∃ S ∈ test U, ¬Accurate (sample t H X) U S s δ
  have site (U : Finset (Fin n)) (m : U ∈ Fourier.lower n (b+1)) :
      pr A p (fail U) ≤ 2^(2^b:ℕ)*(2*exp (-(u*δ/2*n))) := by
    have low : U.card ≤ b := Nat.le_of_lt_succ (mem_filter.mp m).2
    have small : (test U).card ≤ 2^(2^b:ℕ) := by
      apply (card_filter_le _ _).trans
      rw [card_powerset,card_powerset]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) low)
    have per (S) (hS : S ∈ test U) :
        pr A p (fun X => ¬Accurate (sample t H X) U S s δ) ≤ 2*exp (-(u*δ/2*n)) := by
      have v := (mem_filter.mp hS).2
      have k : (S.card:ℝ) ≤ 2^b := by
        exact_mod_cast v.card.trans (Nat.pow_le_pow_right (by decide) low)
      apply reg.accurate hp hp' sp ss rp v (by omega) _ up (complexity_pos b h).le one budget
      · unfold complexity; linarith [Nat.cast_nonneg (α := ℝ) h]
      · unfold complexity; linarith [show (0:ℝ) ≤ 2^b by positivity]
      exact le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) k 2) rp) pair
    apply le_trans (pr_union_le hp hp' (test U)
      (fun S X => ¬Accurate (sample t H X) U S s δ) (fun _ _ h => h))
    apply le_trans (sum_le_sum per)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)
  apply le_trans (pr_union_le hp hp' (Fourier.lower n (b+1)) fail ?_)
  · apply le_trans (sum_le_sum site)
    rw [sum_const,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fourier.lower_count (by omega : 1 ≤ n))) (by positivity))
    unfold error
    push_cast
    exact le_of_eq (by ring)
  intro X _ bad
  unfold Uniform at bad
  push Not at bad
  obtain ⟨U,k,S,v,z⟩ := bad
  have sub : S ⊆ U.powerset := fun i m => mem_powerset.mpr (v i m).1
  exact ⟨U,mem_filter.mpr ⟨mem_univ _,by omega⟩,S,
    mem_filter.mpr ⟨mem_powerset.mpr sub,v⟩,z⟩

theorem uniform_high (b h : ℕ) {ε : ℝ} (ep : 0 < ε) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : Type} {A : Finset α} {H : α → Finset (Fin n)}
      {t : ℕ} {p s ρ : ℝ}, Regular A H t h p s ρ → 0 ≤ p → p ≤ 1 → 0 ≤ s → s ≤ 1 →
      0 ≤ ρ → ((2:ℝ)^b)^2*ρ ≤ δ →
      pr A p (fun X => ¬Uniform (sample t H X) b s δ) ≤ ε := by
  obtain ⟨u,up,one,budget⟩ := constants (complexity_pos b h) dp
  have l := (Fourier.poly_exp (b+1) (show 0 < u*δ/2 by positivity)).const_mul
    (((b:ℝ)+1)*2^(2^b:ℕ)*2)
  rw [mul_zero] at l
  filter_upwards [eventually_gt_atTop (2*b),l.eventually (gt_mem_nhds ep)] with n hn bound
  intro α A H t p s ρ reg hp hp' sp ss rp pair
  exact (regular_all reg hp hp' sp ss rp hn pair up one budget).trans (le_of_lt bound)

end
end Designs.Pattern
