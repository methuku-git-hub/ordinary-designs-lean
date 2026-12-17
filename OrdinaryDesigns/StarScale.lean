module

public import OrdinaryDesigns.StarMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

open Filter Topology

theorem cheap_exp {c : ℝ} (pc : 0 < c) (M : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, exp (-c*(n:ℕ)) ≤ error n M := by
  have l : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have p := (l.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (M:ℝ)
  rw [mul_zero] at p
  apply eventually_atTop.mp
  filter_upwards [p.eventually (gt_mem_nhds pc),eventually_gt_atTop 0] with n h hn
  change (M:ℝ)*(log n / n) < c at h
  rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hn)] at h
  exact exp_le_exp.mpr (by linarith)

theorem star_all (ht : t ≤ k) (tp : 1 ≤ t) (hn : k ≤ n) (law : Balanced G F w)
    {L : ℕ} {c : ℝ} (pc : 0 < c)
    (cost : 8*c*(L:ℝ) ≤ rate a) (large : exp (-rate a/4*m) ≤ c)
    (cheap : exp (-c*n) ≤ error n (M+(t-1))) :
    prob w (fun (x : Lists n k t m) z => ¬L*m*delta (t-1) (marked G a x z) ≤ n) ≤
      error n M := by
  let P := fun (e : Face n (t-1)) (x : Lists n k t m) z =>
    n < L*m*(marked G a x z ∩ Extension.star t e).card
  have rare (e : Face n (t-1)) (_ : e ∈ univ) : prob w (P e) ≤ error n (M+(t-1)) := by
    have cnt : (Extension.star t e).card ≤ n := by
      change degree (univ : Family n t) e.val ≤ _
      rw [full_degree e (Nat.sub_le _ _),show t-(t-1) = 1 by omega,Nat.choose_one_right]
      exact Nat.sub_le _ _
    exact (star_local ht hn law _ cnt pc cost large).trans cheap
  have size : ((univ : Family n (t-1)).card : ℝ) ≤ exp (((t-1:ℕ):ℝ)*log n) := by
    rw [card_univ,face_count,← power_exact _ (show 0 < n by omega),Nat.cast_le]
    exact Nat.choose_le_pow _ _
  apply (union_card law _ _ P ?_ size (show 0 ≤ error n (M+(t-1)) from (exp_pos _).le) rare).trans_eq
  · rw [error,error,← exp_add,Nat.cast_add]
    congr 1; ring
  intro x z bad
  obtain ⟨S,hS,inc⟩ := Extension.witness _ bad
  obtain ⟨e,he,hh⟩ := mem_biUnion.mp hS
  obtain ⟨hs,wide⟩ := mem_filter.mp hh
  exact ⟨e,he,wide.trans_le (Nat.mul_le_mul_left _
    (card_le_card (subset_inter inc (mem_powerset.mp hs))))⟩

theorem choose_star (M t : ℕ) {L : ℕ} (lp : 0 < L) (nz : a ≠ 0) :
    ∃ m₀ n₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ n₀, ∀ k : ℕ, t ≤ k → 1 ≤ t → k ≤ n →
    ∀ {G : Family n t} {F : Family n k} {w : Face n k → ℝ}, Balanced G F w →
    prob w (fun (x : Lists n k t m) z => ¬L*m*delta (t-1) (marked G a x z) ≤ n) ≤
      error n M := by
  let c := rate a / (8*(L:ℝ))
  have rp := rate_pos nz
  have pc : 0 < c := by unfold c; positivity
  have eq : 8*c*L = rate a := by unfold c; field_simp
  obtain ⟨m₀,h⟩ := exists_nat_gt ((-4*log c)/rate a)
  obtain ⟨n₀,cheap⟩ := cheap_exp pc (M+(t-1))
  refine ⟨m₀,n₀,?_⟩
  intro m hm n hn k ht tp big G F w law
  apply star_all ht tp big law pc eq.le _ (cheap n hn)
  apply (le_log_iff_exp_le pc).mp
  have z := (div_lt_iff₀ rp).mp (h.trans_le (Nat.cast_le.mpr hm))
  linarith

end
end Designs.Thin
