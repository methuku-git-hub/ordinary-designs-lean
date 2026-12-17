module

public import OrdinaryDesigns.LowCharge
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

theorem slice_bound (p : ∀ I, 0 ≤ v I) (U : Finset (Site n)) (s : ℕ) :
    mass v (aboveSize U s) ≤ mass v (sameSize U s) + mass v (aboveSize U (s+1)) := by
  apply le_trans _ (union_mass p _ _)
  apply mono p
  intro I m
  obtain ⟨i,l⟩ := mem_filter.mp m
  rcases l.eq_or_lt with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨i,e.symm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨i,e⟩)

/-- The coefficient is fixed before the reference accuracy and the
density. Descending induction counts choices of size at least s. -/
theorem descending (st : s ≤ t) (cp : 0 < C) (tp : ∀ j, 0 < τ j) (g : gap t C τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} {U : Finset (Site n)} {K : Site n → Family n t}
      {v : Site n → ℝ} {w : Face n t → ℝ} {a ξ : ℝ} {D : Family n t}
      {past : Site n → Finset (Site n)},
      LowRun U past D K w a τ → LowCosts U K w v a C ξ →
      mass (reference t a) (aboveSize U s) ≤
        M * (mass w D + ξ * mass (reference t a) U) := by
  induction st using Nat.decreasingInduction with
  | self =>
    refine ⟨1,one_pos,?_⟩
    intro n U K v w a ξ D past h c
    have e : aboveSize U t = ∅ := eq_empty_of_forall_notMem fun _ m =>
      (mem_filter.mp (h.low (mem_filter.mp m).1)).2.not_ge (mem_filter.mp m).2
    rw [e,one_mul,show mass (reference t a) (∅ : Finset (Site n)) = 0 from sum_empty]
    exact add_nonneg (nonneg c.prices D) (mul_nonneg c.error.le
      (nonneg (fun S => (c.price S).le) U))
  | of_succ s st ih =>
    obtain ⟨M,mp,old⟩ := ih
    let B := 2^t * (1+C*M) + 2*C*2^t
    have bp : 0 < B := by unfold B; positivity
    have sp := tp s
    refine ⟨B/(τ s/2)+M,by positivity,?_⟩
    intro n U K v w a ξ D past h c
    let x := mass w D + ξ * mass (reference t a) U
    have zp := nonneg c.prices D
    have up := mul_nonneg c.error.le (nonneg (fun S => (c.price S).le) U)
    have seed : mass w D ≤ x := le_add_of_nonneg_right up
    have err : ξ * mass (reference t a) U ≤ x := le_add_of_nonneg_left zp
    rw [add_mul]
    apply (slice_bound (fun S => (c.price S).le) U s).trans
    apply add_le_add _ (old h c)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' (by positivity : 0 < τ s/2)).mpr
    apply (h.layer c tp g st).trans
    calc
      _ ≤ 2^t * (x + C*(M*x)) + (2*C*2^t)*x := by
        rw [mul_assoc (2*C*2^t)]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add seed
          (mul_le_mul_of_nonneg_left (old h c) cp.le)) (by positivity))
          (mul_le_mul_of_nonneg_left err (by positivity))
      _ = B * x := by unfold B; ring

def Budgeted (t : ℕ) (τ : ℕ → ℝ) (C ξ L : ℝ) :=
  ∀ {n : ℕ} {U : Finset (Site n)} {K : Site n → Family n t}
    {v : Site n → ℝ} {w : Face n t → ℝ} {a : ℝ} {D : Family n t}
    {past : Site n → Finset (Site n)},
    LowRun U past D K w a τ → LowCosts U K w v a C ξ →
    mass (reference t a) U ≤ L * mass w D

theorem low_total (cp : 0 < C) (tp : ∀ j, 0 < τ j) (g : gap t C τ) :
    ∃ ξ L : ℝ, 0 < ξ ∧ 0 < L ∧ Budgeted t τ C ξ L := by
  obtain ⟨M,mp,total⟩ := descending (Nat.zero_le _) cp tp g
  refine ⟨1/(2*M),2*M,by positivity,by positivity,?_⟩
  intro n U K v w a D past h c
  have y := total h c
  rw [show aboveSize U 0 = U by simp [aboveSize],mul_add,← mul_assoc M] at y
  have l : M*(1/(2*M)) = 1/2 := by field_simp
  rw [l] at y
  linarith only [y]

end
end Designs.Prune
