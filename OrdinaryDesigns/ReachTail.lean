module

public import OrdinaryDesigns.TileWitness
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

theorem union_bound {α ι : Type} {E : Finset α} {f : Finset α → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Finset ι) (g : ι → Finset α → Prop)
    (cover : ∀ Q ⊆ E, f Q → ∃ i ∈ I, g i Q)
    (each : ∀ i ∈ I, pr E p (g i) ≤ d) :
    pr E p f ≤ I.card*d := by
  apply (pr_union_le hp hp' I g cover).trans
  exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem root_bound {j : ℕ} {f : Family n k → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (g : Face n j → Family n k → Prop)
    (cover : ∀ Q ⊆ K, f Q → ∃ e, g e Q)
    (each : ∀ e, pr K p (g e) ≤ d) (dp : 0 ≤ d) :
    pr K p f ≤ (n:ℝ)^j*d := by
  apply (union_bound hp hp' univ g (fun Q s b => by simpa using cover Q s b)
    (fun e _ => each e)).trans
  apply mul_le_mul_of_nonneg_right _ dp
  rw [card_univ,face_count,N]
  exact_mod_cast Nat.choose_le_pow n j

def price (k t h m : ℕ) (u D : ℝ) :=
  (m+1:ℝ)*((D^m)*(2^((1+h^t)*(m*b k t))*(2*exp (-(u*D*m)))))

theorem reach_tail (sep : SeparateTiles tiles) (sh : Shape h tiles)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (budget : (delta t K:ℝ)*p ≤ D)
    (large : (b k t:ℝ) ≤ c*D) (ap : 0 ≤ a) (scale : a*b k t ≤ 1)
    (cheap : 2*(a*b k t)^2 ≤ a*c) (dp : 1 ≤ D) (m : ℕ) (e : Face n t) :
    pr K p (fun Q => 2*m ≤ (reach tiles (Draw.star Q e) ∩ bad t K p (2*(c*D)) Q).card) ≤
      price k t h m (a*c/2) D := by
  let F := localized tiles K p (2*(c*D)) m
  let cost := 2^((1+h^t)*(m*b k t))*(2*exp (-(a*c/2*D*m)))
  have pos : 0 ≤ cost := by unfold cost; positivity
  let E := Draw.star K e
  have bd (j : ℕ) (mj : j ∈ range (m+1)) :
      pr K p (fun Q => ∃ H ∈ E.powersetCard j, F H Q) ≤ D^m * cost := by
    have le : j ≤ m := Nat.le_of_lt_succ (mem_range.mp mj)
    have one (H) (z : H ∈ E.powersetCard j) : pr K p (F H) ≤ p^j*cost := by
      obtain ⟨i,cj⟩ := mem_powersetCard.mp z
      have hle := cj.le.trans le
      have z := few_bad hp hp' (i.trans (filter_subset _ _)) budget large ap scale cheap
        (reach tiles H) m (Nat.cast_le.mpr hle)
      apply z.trans
      rw [cj]
      unfold cost
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (reach_size sep sh hle)) (by positivity)) (pow_nonneg hp _)
    have s : (E.card:ℝ)*p ≤ D := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (degree_le_delta K e)) hp).trans budget
    apply (union_bound hp hp' (E.powersetCard j) F (fun _ _ b => b) one).trans
    rw [← mul_assoc,card_powersetCard]
    apply mul_le_mul_of_nonneg_right _ pos
    calc
      _ ≤ (E.card:ℝ)^j*p^j := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_pow E.card j) (pow_nonneg hp _)
      _ ≤ D^m := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) s j).trans (pow_le_pow_right₀ dp le)
  apply (union_bound hp hp' (range (m+1))
    (fun j Q => ∃ H ∈ E.powersetCard j, F H Q)
    (fun Q => large_reach tiles K Q p (2*(c*D)) e) bd).trans_eq
  rw [card_range,Nat.cast_add,Nat.cast_one]
  rfl

end
end Designs.Trimming
