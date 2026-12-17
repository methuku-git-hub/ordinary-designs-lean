module

public import OrdinaryDesigns.SurvivingCounts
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

open Trials Signed
variable {m d : ℕ} {R : Finset (Fin m)} {X Y : Finset (Fin m ↪ Fin n)}
  {f g : Fin m ↪ Fin n}

variable {N b' : ℕ} {δ x y q ν C₀ Λ : ℝ}

def unitCost (t : ℕ) (R : Finset (Fin m)) (L : ℝ) : ℝ :=
  2*t.factorial * (2*factor (tilePrice m t) L) * 2 * R.card.choose t

theorem unitCost_pos (t : ℕ) (tr : t ≤ R.card) (lp : 0 < L) :
    0 < unitCost t R L := by
  have f := (price_bounds m t).1
  have p := Nat.factorial_pos t
  have h := Nat.choose_pos tr
  unfold unitCost factor; positivity

theorem damage_small (ap : 0 < a) (np : 1 ≤ n) (sa : q ≤ 2*a)
    (lp : 0 < L) (vp : 0 < ν) (cost : unitCost t R L * ν < 1)
    (lim : ((X \ Y).card:ℝ) ≤ ν*q*n^t)
    (pay : mass (charged G a) D ≤
      2*factor (tilePrice m t) L * (((X \ Y).card:ℝ) * R.card.choose t)) :
    2*t.factorial*mass (charged G a) D < a*n^t := by
  have f := (price_bounds m t).1
  have p : 0 < factor (tilePrice m t) L := by unfold factor; positivity
  have pos : 0 < n := np
  have u : ((X \ Y).card:ℝ) ≤ ν*(2*a)*n^t := lim.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sa vp.le) (by positivity))
  have b := pay.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)) (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(t.factorial:ℝ)))
  unfold unitCost at cost
  linarith only [mul_lt_mul_of_pos_right cost (by positivity : 0 < a*(n:ℝ)^t)]

theorem Plan.robust (p : Plan t b (tilePrice m t) γ x τ ρ r ξ η L)
    (setup : Tolerances t b N ε δ γ x) (tp : 1 ≤ t) (tb : t ≤ b) (sb : b' ≤ b)
    (bn : b ≤ n) (ap : 0 < a) (al : a ≤ 1) (sa : q ≤ 2*a) (tr : t ≤ R.card)
    (vp : 0 < ν) (cost : unitCost t R L * ν < 1)
    (cnt : Counts (sample t (points R) X) b a δ)
    (cl : ClosureAt (sample t (points R) X) a Λ C₀)
    (pair : LowerPairs t R a ξ X) (row : RowBound (sample t (points R) X) b a r η) :
    Robust (t := t) R (ν*q*n^t) (fun _ => Retained N b' a ε Λ C₀) X := by
  intro Y i sep lim
  let G := sample t (points R) X
  let D := G \ sample t (points R) Y
  let K := kill G R Y
  obtain ⟨U,past,h,done⟩ := run (active G D K a γ τ)
  let S := survivors R Y U
  refine ⟨S,filter_subset _ _,?_⟩
  rw [union_sample,survivors_eq i sep]
  have np := tp.trans (tb.trans bn)
  have cp := (price_bounds m t).1
  obtain ⟨low,high⟩ := choice_costs i sep tr ap al p.tolerance setup.dl tb bn np cnt pair U
  have f : 0 < factor (tilePrice m t) L := add_pos one_pos (mul_pos cp p.lp)
  have pay := (p.cost cp setup.gp al h low high row).trans (mul_le_mul_of_nonneg_left
    (seed_cost ap al t R Y X) (by positivity))
  exact survivors_good setup tp tb sb bn ap al cnt cl (h.heavy cnt setup.dl tb bn ap al)
    (fun _ l j => p.low_stopped done ap l j) (fun _ m => clean_survivor m)
    (damage_small ap np sa p.lp vp cost lim pay)
    (fun _ j => root_stopped done j)

end
end Designs.Prune
