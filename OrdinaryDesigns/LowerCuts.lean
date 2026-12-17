module

public import OrdinaryDesigns.SimultaneousCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {I H Y Z : Site n} {B D : Finset (Site n)}
  {R : α → Site n → ℝ} {w : ℕ} {W : Finset (Fin w)}

/-- The test only counts pairs with prescribed intersection. -/
def rect (v : Site n → ℝ) (I : Site n) (B D : Finset (Site n)) :=
  ∑ Y ∈ B, ∑ Z ∈ D, if Y ∩ Z = I then v (Y ∪ Z) else 0

def budget (d : Site n → ℝ) (C ξ : ℝ) (I : Site n) (B D : Finset (Site n)) :=
  C/d I * mass d B * mass d D + ξ * (mass d B + mass d D)

def Mixing (t : ℕ) (a C ξ : ℝ) (v : Site n → ℝ) :=
  ∀ I ∈ lower n t, ∀ B ⊆ lower n t, ∀ D ⊆ lower n t,
    rect v I B D ≤ budget (reference t a) C ξ I B D

def cuts (R : α → Site n → ℝ) : Cost n α := fun I B D i => rect (R i) I B D

theorem sum_cuts (R : α → Site n → ℝ) (A : Finset α)
    (I : Site n) (B D : Finset (Site n)) :
    ∑ i ∈ A, cuts R I B D i = rect (fun Y => ∑ i ∈ A, R i Y) I B D := by
  unfold cuts rect
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [sum_comm]
  apply sum_congr rfl
  intro Z _
  by_cases m : Y ∩ Z = I <;> simp [m]

theorem rect_mono {v u : Site n → ℝ} (I : Site n) (B D : Finset (Site n))
    (h : ∀ Y, v Y ≤ u Y) : rect v I B D ≤ rect u I B D := by
  apply sum_le_sum
  intro Y _
  apply sum_le_sum
  intro Z _
  split
  · exact h _
  exact le_rfl

theorem Mixing.mono {v u : Site n → ℝ} (m : Mixing t a C ξ v)
    (h : ∀ Y, u Y ≤ v Y) : Mixing t a C ξ u :=
  fun i l B p D q => (rect_mono i B D h).trans (m i l B p D q)

def PairMean (A : Finset α) (R : α → Site n → ℝ) (t : ℕ) (a C p : ℝ) :=
  ∀ Y ∈ lower n t, ∀ Z ∈ lower n t,
    p * ∑ i ∈ A, R i (Y ∪ Z) ≤
      C/reference t a (Y ∩ Z) * reference t a Y * reference t a Z

theorem rect_mean (ap : 0 < a) (cp : 0 ≤ C) (mean : PairMean A R t a C p)
    (I : Site n) (b : B ⊆ lower n t) (d : D ⊆ lower n t) :
    p * ∑ i ∈ A, cuts R I B D i ≤
      C/reference t a I * mass (reference t a) B * mass (reference t a) D := by
  rw [sum_cuts,rect,mass,mass,mul_sum,mul_sum (a := C / reference t a I),sum_mul]
  apply sum_le_sum
  intro Y y
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro Z z
  by_cases e : Y ∩ Z = I
  · rw [ite_eq_left e,← e]
    exact mean _ (b y) _ (d z)
  rw [ite_eq_right e,mul_zero]
  unfold reference
  positivity

theorem mixing (ap : 0 < a) (cp : 0 ≤ C) (xp : 0 ≤ ξ)
    (mean : PairMean A R t a C p) (ok : ¬Excess (cuts R) A t p a ξ X) :
    Mixing t a (2*C) ξ (fun Y => ∑ i ∈ X, R i Y) := by
  intro I l B b D d
  rcases B.eq_empty_or_nonempty with e|ne
  · subst B
    simp only [rect,budget,mass,sum_empty,mul_zero,zero_mul,zero_add]
    exact mul_nonneg xp (sum_nonneg fun _ _ => by unfold reference; positivity)
  have h : ¬Over (cuts R) A t p a ξ I B D X := fun m => ok ⟨I,l,B,b,D,d,ne,m⟩
  rw [Over,sum_cuts R X] at h
  apply (le_of_not_gt h).trans
  apply add_le_add _ le_rfl
  apply (mul_le_mul_of_nonneg_left (rect_mean ap cp mean I b d) zero_le_two).trans_eq
  ring

end
end Designs.Cut
