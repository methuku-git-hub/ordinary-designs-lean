module

public import OrdinaryDesigns.TrimRows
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

theorem bad_degree (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (W B : Family n t) :
    (W ∩ expand tiles B).card ≤ (1+h^t)*(expand tiles W ∩ B).card := by
  apply le_trans _ (expand_bound sep (fun _ z => tile_size_bound sh z) (expand tiles W ∩ B))
  exact card_le_card fun e m => exchange (mem_inter.mp m).1 (mem_inter.mp m).2

theorem through_bound (tp : 1 ≤ t) (e : Face n (t-1)) :
    ((univ : Family n t).filter fun f => e.val ⊆ f.val).card ≤ n := by
  change degree _ _ ≤ _
  rw [full_degree e (by omega),show t-(t-1) = 1 by omega,Nat.choose_one_right]
  omega

theorem deletion_event (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (W : Family n t) (size : W.card ≤ n) (r : ℝ) (rp : 0 ≤ r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (budget : (delta t K:ℝ)*p ≤ D)
    (large : (b k t:ℝ) ≤ c*D) (ap : 0 ≤ a) (scale : a*b k t ≤ 1)
    (cheap : 2*(a*b k t)^2 ≤ a*c) (pn : 1 ≤ n)
    (cost : ((1+h^t:ℕ):ℝ)+2 ≤ a*c/2*D*r) :
    pr K p (fun Q => 2*((1+h^t:ℕ):ℝ)*r*n ≤ (W ∩ expand tiles (bad t K p (2*(c*D)) Q)).card) ≤
      exp (-(n:ℝ)) := by
  let x := (1+h^t:ℕ)
  have xp : (0:ℝ) < x := by unfold x; positivity
  have b0 := few_bad hp hp' (empty_subset K) budget large ap scale cheap
    (expand tiles W) (r*n) (by simp; positivity)
  apply le_trans (pr_mono hp hp' ?_ : _ ≤ _) (b0.trans ?_)
  · intro Q _ m
    obtain ⟨U,s,z,sig⟩ := same_side (expand tiles W) K p (2*(c*D)) Q
    refine ⟨empty_subset _,U,s,?_,sig⟩
    let B := bad t K p (2*(c*D)) Q
    have le : ((W ∩ expand tiles B).card : ℝ) ≤ x*(2*U.card:ℝ) := by
      exact_mod_cast (bad_degree sep sh W B).trans (Nat.mul_le_mul_left x z)
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(x:ℝ) by positivity)).mp
    change 2*(x:ℝ)*r*n ≤ ((W ∩ expand tiles B).card : ℝ) at m
    linarith
  rw [card_empty,pow_zero,one_mul]
  have many := (expand_bound sep (fun _ z => tile_size_bound sh z) W).trans
    (Nat.mul_le_mul_left _ size)
  have e : (2:ℝ)^((expand tiles W).card) ≤ exp ((x:ℝ)*n) := by
    apply le_trans (pow_le_pow_right₀ (by norm_num) many)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,x] using Thin.power_pay (x*n)
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply (mul_le_mul e (mul_le_mul_of_nonneg_right two (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  change (x:ℝ)+2 ≤ _ at cost
  linarith [mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg n : (0:ℝ) ≤ _)]

end
end Designs.Trimming
