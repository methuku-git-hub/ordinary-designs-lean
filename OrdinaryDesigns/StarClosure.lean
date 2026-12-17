module

public import OrdinaryDesigns.ClosureRun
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

theorem enlarge {c : ℝ} (h : Mixing t a c ξ v) (ap : 0 < a) (l : c ≤ C) :
    Mixing t a C ξ v := by
  intro I i B b D d
  have p (W : Site n) : 0 ≤ reference t a W := by unfold reference; positivity
  apply (h _ i B b D d).trans
  unfold budget
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right l (p I)) (nonneg p B)) (nonneg p D)) le_rfl

theorem LowRun.star_costs (h : LowRun U past D (starRows A) (fun _ => 1) a τ)
    (ap : 0 < a) (np : 1 ≤ n) (tp : ∀ j, 0 < τ j) (d : D ⊆ A)
    (big : 4 ≤ C) (xp : 0 < ξ) (up : StarBound A a) (lo : Thick A a C)
    (pair : Mixing t a 4 ξ (fun S => degree A S)) :
    LowCosts U (starRows A) (fun _ => 1) (fun S => degree A S) a C ξ := by
  refine ⟨?_,?_,?_,enlarge pair ap big,fun _ => zero_le_one,
    fun _ => Nat.cast_nonneg _,ap,by linarith,xp,np⟩
  · intro S m
    rw [mass_unit]
    exact (up S (h.low m)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (ref_pos ap np _ _).le)
  · intro S m
    rw [mass_unit,double_star,union_idempotent,star_degree]
    exact lo _ (h.low m) (h.active_star ap np tp d m)
  intro T _ S
  rw [mass_unit,double_star,star_degree]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

/-- The same constants work for all densities, all tile sizes and all
subfamilies of the reference sample satisfying the star bounds. -/
theorem closure (t : ℕ) (big : 4 ≤ C) (lp : 0 < L) :
    ∃ ξ C₀ : ℝ, 0 < ξ ∧ 0 < C₀ ∧ ∀ {n : ℕ} {a : ℝ} {G A : Family n t},
      1 ≤ n → 0 < a → A ⊆ G → StarBound A a → Thick A a C →
      Mixing t a 4 ξ (fun S => degree G S) → Closed A a L C₀ := by
  obtain ⟨τ,ξ,C₀,tp,ts,xp,bp,bound⟩ := low_budget t (by linarith : 0 < C)
    (by positivity : 0 < 1/(4*L))
  refine ⟨ξ,C₀,xp,bp,?_⟩
  intro n a G A np ap sub up lo pair D d
  obtain ⟨U,past,h,done⟩ := run (lowActive D (starRows A) (fun _ => 1) a τ)
  have hist := h.low (fun _ => zero_le_one)
  have m := hist.star_costs ap np tp d big xp up lo
    (pair.mono fun S => Nat.cast_le.mpr (degree_mono sub S))
  have b := bound hist m
  rw [mass_unit] at b
  exact ⟨U,hist.low,b,done.light ap lp ts d⟩

end
end Designs.Prune
