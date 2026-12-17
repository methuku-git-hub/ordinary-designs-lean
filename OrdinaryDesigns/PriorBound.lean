module

public import OrdinaryDesigns.LowRules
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

theorem ref_pos (ap : 0 < a) (np : 1 ≤ n) (t : ℕ) (S : Site n) :
    0 < reference t a S := by
  have hn : 0 < n := np
  unfold reference
  positivity

theorem LowCosts.price (h : LowCosts U K w v a C ξ) (S : Site n) :
    0 < reference t a S := ref_pos h.density h.points _ _

theorem LowRun.prior_bound (h : LowRun U past D K w a τ)
    (c : LowCosts U K w v a C ξ) (tp : ∀ j, 0 < τ j) (I : Site n) :
    mass (reference t a) (prior U past I) ≤ C*2^t*τ I.card * reference t a I := by
  have cp := c.pos
  rcases (prior U past I).eq_empty_or_nonempty with q|ne
  · have t' := tp I.card
    have z := c.price I
    rw [q,mass,sum_empty]
    positivity
  obtain ⟨S,m,l,j⟩ := h.last ne
  have b (T) (i : T ∈ prior U past I) :
      reference t a T ≤ C * mass w (starRows (starRows ((past S).biUnion K) I) T) :=
    (c.heavy T (mem_filter.mp i).1).trans (mul_le_mul_of_nonneg_left
      (mono c.prices (prior_star _ j K i)) cp.le)
  apply (sum_le_sum b).trans
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_stars c.prices _ _) cp.le)
  rw [mul_assoc C, mul_assoc C, mul_assoc ((2:ℝ)^t)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.priority S m I l) (by positivity)) cp.le

def gap (t : ℕ) (C : ℝ) (τ : ℕ → ℝ) :=
  ∀ i j, i < j → j < t → C^3*2^t*τ i ≤ τ j/(2*2^t)

theorem LowRun.leading (h : LowRun U past D K w a τ)
    (c : LowCosts U K w v a C ξ) (tp : ∀ j, 0 < τ j) (g : gap t C τ)
    (is : I.card < s) (st : s < t) (V : Finset (Site n)) :
    C * (C/reference t a I * mass (reference t a) V *
      mass (reference t a) (prior U past I)) ≤ τ s/(2*2^t)*mass (reference t a) V := by
  have cp := c.pos
  have ip := c.price I
  have vp := nonneg (fun S => (c.price S).le) V
  calc
    _ ≤ C * (C/reference t a I * mass (reference t a) V *
        (C*2^t*τ I.card * reference t a I)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.prior_bound c tp _)
        (by positivity)) cp.le
    _ = C^3*2^t*τ I.card*mass (reference t a) V := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (g _ _ is st) vp

theorem LowRun.rectangle (h : LowRun U past D K w a τ)
    (c : LowCosts U K w v a C ξ) (tp : ∀ j, 0 < τ j) (g : gap t C τ)
    (is : I.card < s) (st : s < t) (sub : V ⊆ U) :
    C * rect v I (above V I) (prior U past I) ≤
      τ s/(2*2^t)*mass (reference t a) (above V I) +
      2*C*ξ*mass (reference t a) (above U I) := by
  have i : I ∈ lower n t := mem_filter.mpr ⟨mem_univ _,is.trans st⟩
  have left : above V I ⊆ above U I := fun _ m =>
    mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have both : above U I ⊆ lower n t := (filter_subset _ _).trans h.low
  have r := c.pairs _ i _ (left.trans both) _ ((prior_sub (past := past)).trans both)
  apply (mul_le_mul_of_nonneg_left r c.pos.le).trans
  rw [budget,mul_add]
  apply add_le_add (h.leading c tp g is st _)
  have pp := fun S => (c.price S).le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mono pp left) (mono pp prior_sub)) c.error.le) c.pos.le).trans_eq (by ring)

end
end Designs.Prune
