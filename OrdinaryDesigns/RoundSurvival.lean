module

public import OrdinaryDesigns.AdmissibleRound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

variable {a : ℝ}

def reward (B θ : ℝ) := θ/(4*B)

def success (E : Finset ι) (u : ι → Face n k) (G : Family n t)
    (p z : ℝ) (A : Finset ι) := Local.avoid (bad E u p z) (tests E u G) A

theorem survival_gain (reg : Regular C ε D G F X E u)
    (s : Feasible C (b k t) D ε θ δ p a) (sub : W ⊆ G) :
    -((zone E u W).card:ℝ)*p + price (b k t) θ p*(zone E u W).card ≤
      -reward (b k t) θ*W.card := by
  let B := (b k t:ℝ)
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one s.width
  have low := zone_lower reg sub
  have lo : (W.card:ℝ)*(D/2) ≤ ((zone E u W).card:ℝ)*b k t := by
    apply le_trans _ low
    exact mul_le_mul_of_nonneg_left (by nlinarith [s.small,s.positive]) (Nat.cast_nonneg _)
  have cut := mul_le_mul_of_nonneg_right s.cheap
    (Nat.cast_nonneg (α := ℝ) (zone E u W).card)
  have h : (p/2)*((zone E u W).card:ℝ) ≥ reward (b k t) θ*W.card := by
    unfold reward
    rw [← s.eq,div_mul_eq_mul_div (p*D),ge_iff_le,div_le_iff₀ (by positivity : (0:ℝ) < 4*B)]
    try unfold B
    linarith only [mul_le_mul_of_nonneg_right lo s.rate]
  linarith only [cut,h]

theorem survival (reg : Regular C ε D G F X E u)
    (s : Feasible C (b k t) D ε θ δ p a) (sub : W ⊆ G) :
    pr E p (fun A => Disjoint (zone E u W) A ∧ success E u G p (δ*θ*D) A) /
      pr E p (success E u G p (δ*θ*D)) ≤ exp (-reward (b k t) θ*W.card) := by
  have uses : Local.Uses (fun A => Disjoint (zone E u W) A) (zone E u W) :=
    fun _ no _ => by simp only [disjoint_insert_right,and_iff_right no]
  apply ((admissible reg s).conditional uses).trans
  rw [absent p (zone_sub _ _ _)]
  apply (mul_le_mul_of_nonneg_right (miss_exp s.prob _) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (survival_gain reg s sub)

theorem no_contact (ok : success E u G p D A) (sub : A ⊆ E)
    (hi : i ∈ A) (hj : j ∈ A) (hv : v ∈ rows t u i) (hv' : v ∈ rows t u j) : i = j := by
  by_contra ne
  have h : j ∈ neighbors t E u i := mem_zone.mpr ⟨sub hj,v,hv,hv'⟩
  exact ok (.inl (i,j)) (tests_left.mpr ⟨⟨sub hi,sub hj⟩,ne,h⟩) ⟨hi,hj⟩

end
end Designs.Round
