module

public import OrdinaryDesigns.TrimmedSample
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

theorem pr_cases {α : Type} {E : Finset α} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P S T : Finset α → Prop} (inc : ∀ X ⊆ E, P X → S X ∨ T X) :
    pr E p P ≤ pr E p S + pr E p T := by
  rw [pr_split E p P S]
  exact add_le_add (pr_mono hp hp' fun _ _ m => m.2)
    (pr_mono hp hp' fun X i m => (inc X i m.1).resolve_left m.2)

theorem four {α : Type} {E : Finset α} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P S T R Z : Finset α → Prop} (hn : 4 ≤ n)
    (one : pr E p (fun X => ¬S X) ≤ ((n:ℝ)^(q+1))⁻¹)
    (two : pr E p (fun X => ¬T X) ≤ ((n:ℝ)^(q+1))⁻¹)
    (three : pr E p (fun X => ¬R X) ≤ ((n:ℝ)^(q+1))⁻¹)
    (last : pr E p (fun X => ¬Z X) ≤ ((n:ℝ)^(q+1))⁻¹)
    (ok : ∀ X ⊆ E, S X → T X → R X → Z X → P X) :
    pr E p (fun X => ¬P X) ≤ ((n:ℝ)^q)⁻¹ := by
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp : (4:ℝ) ≤ n := by exact_mod_cast hn
  have a : pr E p (fun X => ¬(S X ∧ T X)) ≤ ((n:ℝ)^(q+1))⁻¹ + ((n:ℝ)^(q+1))⁻¹ :=
    (pr_cases hp hp' (fun _ _ h => or_iff_not_imp_left.mpr (fun a b =>
      h ⟨not_not.mp a,b⟩))).trans (add_le_add one two)
  have b : pr E p (fun X => ¬(R X ∧ Z X)) ≤ ((n:ℝ)^(q+1))⁻¹ + ((n:ℝ)^(q+1))⁻¹ :=
    (pr_cases hp hp' (fun _ _ h => or_iff_not_imp_left.mpr (fun a b =>
      h ⟨not_not.mp a,b⟩))).trans (add_le_add three last)
  apply le_trans _ (show _ ≤ ((n:ℝ)^q)⁻¹ from (add_le_add a b).trans ?_)
  · apply pr_cases hp hp'
    exact fun X m h => or_iff_not_imp_left.mpr fun l r =>
      h (ok X m (not_not.mp l).1 (not_not.mp l).2 r.1 r.2)
  have v := mul_le_mul_of_nonneg_right lp (show 0 ≤ ((n:ℝ)^(q+1))⁻¹ by positivity)
  have e : (n:ℝ)*((n:ℝ)^(q+1))⁻¹ = ((n:ℝ)^q)⁻¹ := by rw [pow_succ]; field_simp
  linarith

theorem parameters (k t : ℕ) (cp : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a*b k t ≤ 1 ∧ 2*(a*b k t)^2 ≤ a*c := by
  let v : ℝ := b k t
  have vp : 0 ≤ v := Nat.cast_nonneg _
  obtain ⟨a,ap,h⟩ := exists_between (show (0:ℝ) < min (1/(v+1)) (c/(2*v^2+1)) by positivity)
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  have z := (lt_div_iff₀ (by positivity)).mp l
  have w := (lt_div_iff₀ (by positivity)).mp r
  refine ⟨a,ap,?_,?_⟩
  · change a*v ≤ 1
    linarith
  change 2*(a*v)^2 ≤ a*c
  nlinarith [mul_lt_mul_of_pos_left w ap,sq_nonneg a]

end
end Designs.Trimming
