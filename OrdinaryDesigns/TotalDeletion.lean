module

public import OrdinaryDesigns.DeletedRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

theorem exp_nat (t q : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^t*exp (-(n:ℝ)) ≤ ((n:ℝ)^q)⁻¹ := by
  have l : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have z := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((t:ℝ)+q)
  rw [mul_zero] at z
  filter_upwards [eventually_ge_atTop 1,z.eventually (ge_mem_nhds zero_lt_one)] with n hn e
  rw [mul_comm]
  apply power_decay hn
  change ((t:ℝ)+q)*(log n/n) ≤ 1 at e
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),one_mul] at e
  exact e

theorem demand (rp : 0 < ρ) (ap : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, ρ*log n ≤ D → C ≤ a*D := by
  have s : Tendsto (fun n : ℕ => a*(ρ*log n)) atTop atTop :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop rp).const_mul_atTop ap
  filter_upwards [s.eventually (eventually_ge_atTop C)] with n e
  exact fun D h => e.trans (mul_le_mul_of_nonneg_left h ap.le)

theorem lost_rows (k t h q : ℕ) (tp : 1 ≤ t) (rp : 0 < ρ) (cp : 0 < c) (ap : 0 < a)
    (scale : a*b k t ≤ 1) (cheap : 2*(a*b k t)^2 ≤ a*c) {ξ : ℝ} (xp : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (tiles : Finset (Family n t)) (K : Family n k) (p D : ℝ),
      SeparateTiles tiles → Shape h tiles → 0 ≤ p → p ≤ 1 →
      (delta t K:ℝ)*p ≤ D → ρ*log n ≤ D →
      pr K p (fun Q => ξ*n < (delta (t-1) (expand tiles (bad t K p (2*(c*D)) Q)):ℝ)) ≤
        ((n:ℝ)^q)⁻¹ := by
  let r := ξ/(2*((1+h^t:ℕ):ℝ))
  have pos : 0 < r := by unfold r; positivity
  have eq : 2*((1+h^t:ℕ):ℝ)*r = ξ := mul_div_cancel₀ _ (by positivity)
  filter_upwards [demand rp (show 0 < a*c/2*r by positivity) (((1+h^t:ℕ):ℝ)+2),
    demand rp cp (b k t),exp_nat (t-1) q,eventually_ge_atTop 1] with n pre large ex pn
  intro tiles K p D sep sh hp hp' budget high
  let W (e : Face n (t-1)) := (univ : Family n t).filter fun f => e.val ⊆ f.val
  have cost : ((1+h^t:ℕ):ℝ)+2 ≤ a*c/2*D*r := by linarith [pre D high]
  apply le_trans _ ex
  apply root_bound hp hp'
    (fun e Q => 2*((1+h^t:ℕ):ℝ)*r*n ≤ (W e ∩ expand tiles (bad t K p (2*(c*D)) Q)).card)
    _ (fun e => deletion_event sep sh _ (through_bound tp e) r pos.le hp hp'
      budget (large _ high) ap.le scale cheap pn cost) (exp_pos _).le
  intro Q _ wide
  let R := expand tiles (bad t K p (2*(c*D)) Q)
  rcases (univ : Family n (t-1)).eq_empty_or_nonempty with no|ne
  · change ξ*n < (delta (t-1) R:ℝ) at wide
    simp [delta,no] at wide
    exact False.elim (not_lt.mpr (by positivity) wide)
  obtain ⟨e,_,me⟩ := exists_mem_eq_sup _ ne (fun e => degree R e.val)
  have id : W e ∩ R = R.filter (fun f => e.val ⊆ f.val) := by
    ext x; simp [W,and_comm]
  refine ⟨e,?_⟩
  change ξ*n < (delta (t-1) R:ℝ) at wide
  rw [delta,me] at wide
  rw [eq]
  change ξ*n ≤ ((W e ∩ R).card:ℝ)
  rw [id]
  exact wide.le

end
end Designs.Trimming
