module

public import OrdinaryDesigns.TestCoincidence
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

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

variable {r : Face n (2*t)} {P : Pick n t → Prop} {D : ℝ} {q : ℕ}

def constant (b : ℕ) := multiplicity b * bulk b

theorem constant_pos (b : ℕ) : 0 < constant b :=
  mul_pos (by unfold multiplicity; positivity) (bulk_pos _)

theorem Setup.pointwise (h : Setup G k (width k t) a δ)
    (al : a ≤ 1) (dp : 0 < δ) (l : δ ≤ D)
    (large : 1 ≤ a^(maxPower (width k t))*δ*(n:ℝ))
    (s : S.card ≤ t) (x : X.card ≤ width k t) (base : tile t S ⊆ G)
    (tight : ∀ i, ValidPick G k (width k t) i → finish S i = X → P i →
      Disjoint S i.1.val → 1 ≤ D) :
    h.draw.prob (fun i => finish S i = X ∧ P i) ≤
      constant (width k t)*(price G a S.card X * D) := by
  rw [constant,mul_assoc]
  apply h.routes s x (mul_nonneg (bulk_pos _).le
    (mul_nonneg (price_nn _ h.ap _ _) (dp.le.trans l)))
  intro i ok e p
  have root := i.1.property
  have le : i.1.val.card+S.card ≤ width k t := by unfold width; omega
  have qb := (num_keys i.1.val S t).trans (Nat.pow_le_pow_right (by decide) le)
  have last := ok.last s
  rw [e] at last
  have z := (mem_completions.mp last).1
  have ub := stage_bound i.1.val S ok.1
  have w := stage_width root s ok.1
  apply (cost_upper h.ap qb).trans
  apply mul_le_mul_of_nonneg_left _ (bulk_pos _).le
  apply rate h.np h.ap al dp l large (exp_bound qb h.kb w (s.trans (h.ht.trans h.kb)))
  · unfold pointsUsed
    omega
  intro eq
  unfold pointsUsed at eq
  have fresh : Fresh i.1.val S i.2.1 := fresh_of_size ok.1 (by omega)
  have ct := fresh.count ok.1 base last
  rw [z] at ct
  exact ⟨ct,tight i ok e p fresh.disjoint⟩

theorem Setup.any_set (h : Setup G k (width k t) a δ)
    (al : a ≤ 1) (dp : 0 < δ) (large : 1 ≤ a^(maxPower (width k t))*δ*(n:ℝ))
    (s : S.card ≤ t) (x : X.card ≤ width k t) (base : tile t S ⊆ G) :
    h.draw.prob (fun i => finish S i = X) ≤ constant (width k t)*price G a S.card X := by
  simpa using h.pointwise (P := fun _ => True) al dp (by linarith [h.dl] : δ ≤ 1)
    large s x base (fun _ _ _ _ _ => le_rfl)

theorem Setup.bad_set (h : Setup G k (width k t) a δ)
    (al : a ≤ 1) (dp : 0 < δ) (large : 1 ≤ a^(maxPower (width k t))*δ*(n:ℝ))
    (inc : A ⊆ G) (m : e ∈ A) (x : X.card ≤ width k t) :
    h.draw.prob (fun i => finish e.val i = X ∧ ¬(probe k i).Prepared A e) ≤
      constant (width k t)*(price G a t X * risk G A δ X) := by
  have l : δ ≤ risk G A δ X := le_add_of_nonneg_right (bit_pos _)
  have q : ∀ i : Pick n t, ValidPick G k (width k t) i → finish e.val i = X →
      ¬(probe k i).Prepared A e → Disjoint e.val i.1.val → 1 ≤ risk G A δ X := by
    intro i ok eq no sep
    subst X
    have bad : spoiled G A (finish e.val i) := by
      by_contra pos
      exact no (ok.prepared m sep pos)
    rw [risk,bit_yes bad]
    exact le_add_of_nonneg_left dp.le
  simpa only [e.property] using h.pointwise al dp l large e.property.le x
    (tile_single (inc m)) q

end
end Designs.Testing
