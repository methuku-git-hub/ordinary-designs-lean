module

public import OrdinaryDesigns.TestBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

variable {P : α → Probe n k t} {box : Site n → α → Site n}

theorem Bounds.expense (h : Bounds μ P box G A b a δ M) (cnt : Counts G b a δ)
    (ap : 0 < a) (dl : δ ≤ 1) (mp : 0 < M) (np : 0 < n) (hn : b ≤ n) (m : u ∈ G) :
    ∑ i ∈ μ.support, μ.p i * (P i).expense a u ≤ major b M := by
  let Q (S : Site n) (i : α) := Disjoint S (P i).R ∧ (P i).Reaches S u
  have eq (i : α) : (P i).expense a u =
      ∑ S ∈ Fourier.lower n t, reference t a S * bit (Q S i) := by
    rw [Probe.expense,sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases q : Q S i
    · rw [bit_yes q,mul_one,ite_eq_left q]
    rw [bit_no q,mul_zero,ite_eq_right q]
  have each (S) (j : S ∈ Fourier.lower n t) (X) (x : X ∈ boxes b u.val) :
      reference t a S * μ.prob (fun i => box S i = X ∧ Q S i) ≤ M*price G a t X := by
    have l := (mem_filter.mp j).2
    have q := (Law.mono (Q := fun i => box S i = X ∧ Q S i) (fun _ _ z => z.1)).trans
      (h.lower S l X (mem_filter.mp x).2.2)
    apply (mul_le_mul_of_nonneg_left q (by unfold reference; positivity :
      0 ≤ reference t a S)).trans_eq
    rw [mul_left_comm,expense_scale l]
  have lim := cnt.boxes ap dl np hn (tile_single m)
  rw [u.property] at lim
  simp_rw [eq]
  apply (Law.by_box (T := Fourier.lower n t) (cost := reference t a) (F := fun X => M*price G a t X) (H := u.val) (b := b) (μ := μ) (box := box) (Q := Q) Function.injective_id
    (fun _ _ => by unfold reference; positivity) (fun _ => mul_nonneg mp.le (price_nn _ ap _ _))
    (fun S j => h.size S (mem_filter.mp j).2.le)
    (fun S j i l q => h.reaches S (mem_filter.mp j).2.le i l u q.2) each).trans
  rw [← mul_sum,major,← mul_assoc]
  exact mul_le_mul_of_nonneg_left lim (by positivity)

theorem filter_cost {T : Finset ι} (Q : ι → Prop) [DecidablePred Q] (c : ℝ) :
    c * ((T.filter Q).card:ℝ) = ∑ j ∈ T, c * bit (Q j) := by
  rw [card_filter,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : Q i <;> simp [h]

end
end Designs.Testing
