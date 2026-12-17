module

public import OrdinaryDesigns.TestIncidence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

/-- All costs are charged through one bounded set of points for each
argument of a probe. For a full row it is exactly its search set. -/
structure Bounds (μ : Law α) (P : α → Probe n k t) (box : Site n → α → Site n)
    (G A : Family n t) (b : ℕ) (a δ M : ℝ) : Prop where
  size : ∀ S : Site n, S.card ≤ t → ∀ i ∈ μ.support, S ⊆ box S i ∧ (box S i).card ≤ b
  reaches : ∀ S : Site n, S.card ≤ t → ∀ i ∈ μ.support, ∀ u : Face n t,
    (P i).Reaches S u → u.val ⊆ box S i
  search : ∀ e : Face n t, ∀ i ∈ μ.support, (P i).X e = box e.val i
  lower : ∀ S : Site n, S.card < t → ∀ X : Site n, X.card ≤ b →
    μ.prob (fun i => box S i = X) ≤ M*price G a S.card X
  row : ∀ e ∈ A, ∀ X : Site n, X.card ≤ b →
    μ.prob (fun i => box e.val i = X) ≤ M*price G a t X
  failure : ∀ e ∈ A, ∀ X : Site n, X.card ≤ b →
    μ.prob (fun i => box e.val i = X ∧ ¬(P i).Prepared A e) ≤
      M * (price G a t X * risk G A δ X)

theorem expense_scale (s : S.card < t) (G : Family n t) (a : ℝ) (X : Site n) :
    reference t a S * price G a S.card X = price G a t X := by
  rw [reference,price,price,Nat.choose_self,Nat.choose_eq_zero_of_lt s,pow_zero,pow_one]
  have eq : (n:ℝ)^(t-S.card)*n^S.card = n^t := by rw [← pow_add,Nat.sub_add_cancel s.le]
  simp only [one_mul]
  rw [← eq]
  ring

theorem search_scale (ht : t ≤ k) (G : Family n t) (a : ℝ) (X : Site n) :
    scale n k t t a * price G a t X = price G a k X := by
  rw [scale,price,price,Nat.choose_self]
  have eq : (n:ℝ)^(k-t)*n^t = n^k := by rw [← pow_add,Nat.sub_add_cancel ht]
  have p : a^(k.choose t - 1)*a^1 = a^(k.choose t) := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.choose_pos ht)]
  rw [← eq,← p]
  ring

def major (b : ℕ) (M : ℝ) := 2^b * M * cube b

theorem major_pos (b : ℕ) (p : 0 < M) : 0 < major b M :=
  mul_pos (by positivity) (cube_pos b)

end
end Designs.Testing
