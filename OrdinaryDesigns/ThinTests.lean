module

public import OrdinaryDesigns.LocalWeights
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

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Lopsided Filter Topology
variable {J a D : ℝ}

theorem thin_tests (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T)
    (lp : 0 < l) (jp : 0 ≤ J) (ls : l*b k t ≤ 1) (limit : exp (l*b k t) ≤ 2)
    (light : Light M k tiles l (l/2)) (heavy : Heavy M k tiles l J)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (bp : 4*p^2*b k t*delta t K*delta t K ≤ l/2) (cp : 2*(exp (-J)*p)*delta t K ≤ l/2)
    (det : ∀ f ∈ reps M k tiles A, 64*l*wt f ≤ (detects K f).card*p) :
    ∃ Q ⊆ K, IsPacking t Q ∧ Detect M tiles A Q l := by
  let x := 4*p^2*b k t*delta t K + 2*(exp (-J)*p)
  let y := l/2*b k t
  have xp : 0 ≤ x := by unfold x; positivity
  have yp : y ≤ 1 := by unfold y; linarith
  have yl : exp (2*y) ≤ 2 := by rwa [show 2*y = l*b k t by unfold y; ring]
  have size : x*delta t K ≤ l := by unfold x; rw [add_mul]; linarith
  have lb := record_costs lp.le (by positivity : (0:ℝ) ≤ l/2) light
    (by positivity : 0 ≤ exp (-J)*p) (by linarith : l/2+2*(exp (-J)*p)*delta t K ≤ l) limit A l
  have ub := pair_costs K t p
  have paid := record_price heavy jp lp.le hp (by linarith) xp yp size det
  have paid' := pair_price (x := x) K t hp hp' yl
  obtain ⟨Q,q,ok,good⟩ := joint_avoid ub lb (le_refl x) (by rw [zero_add])
    hp (by linarith) paid' paid
  exact ⟨Q,q,avoid_pairs q ok,detect_of_avoid sep sub cover q good⟩

/-- First choose all constants in the packing argument. The eventual tile
size can then be selected before the degree scale and ambient order. -/
theorem thin_constants (k t : ℕ) (cp : 0 < c) :
    ∃ l a J : ℝ, 0 < l ∧ 0 < a ∧ 0 ≤ J ∧ a ≤ 1/2 ∧ l*b k t ≤ 1 ∧
      exp (l*b k t) ≤ 2 ∧ 4*a^2*b k t ≤ l/2 ∧ exp (-J) ≤ l/2 ∧ 64*l ≤ c*a := by
  let v : ℝ := b k t
  have vp : 0 ≤ v := Nat.cast_nonneg _
  have logp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨a,ap,small⟩ := exists_between (show (0:ℝ) < min (1/2)
    (min (c/(512*(v+1))) (min (64/(c*(v+1))) (64*log 2/(c*(v+1))))) from by positivity)
  obtain ⟨as,u⟩ := lt_min_iff.mp small
  obtain ⟨s,u⟩ := lt_min_iff.mp u
  obtain ⟨d,e⟩ := lt_min_iff.mp u
  have z := (lt_div_iff₀ (by positivity)).mp s
  have y := (lt_div_iff₀ (by positivity)).mp d
  have w := (lt_div_iff₀ (by positivity)).mp e
  let l := c*a/64
  have lp : 0 < l := by unfold l; positivity
  have le : l*v ≤ 1 := by unfold l; nlinarith [mul_pos cp ap]
  have ex : exp (l*v) ≤ 2 := (exp_le_exp.mpr
    (by unfold l; nlinarith [mul_pos cp ap] : l*v ≤ log 2)).trans_eq (exp_log (by norm_num))
  let J := max 0 (-log (l/2))
  have price : exp (-J) ≤ l/2 :=
    (exp_le_exp.mpr (neg_le.mp (le_max_right 0 (-log (l/2))))).trans_eq (exp_log (by positivity))
  refine ⟨l,a,J,lp,ap,le_max_left _ _,as.le,le,ex,?_,price,by unfold l; linarith⟩
  change 4*a^2*v ≤ c*a/64/2
  nlinarith [mul_lt_mul_of_pos_right z ap,sq_nonneg a]

/-- Packing selection in §12. D bounds the degree of the available
blocks. The guaranteed coefficient is uniform for all D ≥ 1. -/
theorem detecting_packing (ht : t < k) (tp : 1 ≤ t) (M : ℕ) [NeZero M] (cp : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop,
      ∀ {n : ℕ} (tiles : Finset (Family n t)) (A : Family n t) (K : Family n k) (D : ℝ),
        SeparateTiles tiles → Shape h tiles → (∀ T ∈ tiles, T ⊆ A) →
        (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) → 1 ≤ D → (delta t K : ℝ) ≤ D →
        Detect M tiles A K (c*D) → ∃ Q ⊆ K, IsPacking t Q ∧ Detect M tiles A Q γ := by
  obtain ⟨l,a,J,lp,ap,jp,as,ls,lim,pa,pe,hc⟩ := thin_constants k t cp
  refine ⟨l,lp,?_⟩
  filter_upwards [eventual_light ht tp M lp (half_pos lp),eventual_heavy ht M lp J] with h v w
  intro n tiles A K D sep sh sub cover dp size det
  have pos : 0 < D := by linarith
  let p := a/D
  have hp : 0 < p := by unfold p; positivity
  have eq : p*D = a := div_mul_cancel₀ a pos.ne'
  have hp' : p ≤ 1/2 := by nlinarith
  have pr : p*delta t K ≤ a := (mul_le_mul_of_nonneg_left size hp.le).trans_eq eq
  refine thin_tests sep sub cover lp jp ls lim (v tiles sh sep) (w tiles sh)
    hp.le hp' ?_ ?_ ?_
  · apply le_trans _ pa
    rw [show 4*p^2*b k t*delta t K*delta t K = 4*(p*delta t K)^2*b k t by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) pr 2) (by norm_num)) (Nat.cast_nonneg _)
  · apply le_trans _ pe
    rw [show 2*(exp (-J)*p)*delta t K = exp (-J)*(2*(p*delta t K)) by ring]
    exact mul_le_of_le_one_right (exp_pos _).le (by linarith)
  intro f m
  apply le_trans _ (mul_le_mul_of_nonneg_right (det f m) hp.le)
  rw [show c*D*(wt f:ℝ)*p = c*(p*D)*wt f by ring,eq]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

end
end Designs.Fourier
