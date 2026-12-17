module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Draw
open Finset
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [Fintype α] {d : ℕ}

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_pos (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> simp
@[simp] theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := ite_eq_left hp
@[simp] theorem bit_no {p : Prop} (hp : ¬p) : bit p = 0 := ite_eq_right hp

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_yes hp,bit_yes (h hp)]
  rw [bit_no hp]; exact bit_pos _

def chance (P : α → Prop) := 𝔼 x, bit (P x)

theorem chance_card (P : α → Prop) [DecidablePred P] :
    chance P = ((univ.filter P).card : ℝ) / Fintype.card α := by
  rw [chance,Fintype.expect_eq_sum_div_card,card_filter,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

theorem chance_nonneg (P : α → Prop) : 0 ≤ chance P := expect_nonneg fun _ _ => bit_pos _

theorem chance_le [Nonempty α] (P : α → Prop) : chance P ≤ 1 :=
  expect_le univ_nonempty (fun _ _ => by unfold bit; split <;> simp)

theorem chance_mono {P Q : α → Prop} (imp : ∀ x, P x → Q x) : chance P ≤ chance Q :=
  expect_le_expect fun x _ => bit_mono (imp x)

theorem bit_exists {s : Finset β} {P : β → Prop} {q : Prop} (h : q → ∃ j ∈ s, P j) :
    bit q ≤ ∑ j ∈ s, bit (P j) := by
  by_cases b : q
  · obtain ⟨j,hj,v⟩ := h b
    exact (bit_mono (fun _ => v)).trans (single_le_sum (fun _ _ => bit_pos _) hj)
  rw [bit_no b]
  exact sum_nonneg fun _ _ => bit_pos _

theorem union_chance {s : Finset β} {P : β → α → Prop} {Q : α → Prop}
    (h : ∀ x, Q x → ∃ j ∈ s, P j x) : chance Q ≤ ∑ j ∈ s, chance (P j) := by
  simp only [chance]
  rw [← expect_sum_comm]
  exact expect_le_expect fun x _ => bit_exists (h x)

/-- Replacing one independent letter by a fresh one leaves the full law
unchanged. The proof swaps it with the auxiliary letter. -/
theorem resample [Nonempty α] (f : (Fin d → α) → ℝ) (j : Fin d) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 u, f (Function.update x j u) := by
  let e : ((Fin d → α) × α) ≃ ((Fin d → α) × α) :=
    { toFun := fun z => (Function.update z.1 j z.2,z.1 j)
      invFun := fun z => (Function.update z.1 j z.2,z.1 j)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  have eq := Fintype.expect_equiv e
    (fun z => f (Function.update z.1 j z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at eq
  simpa only [Fintype.expect_const] using eq.symm

/-- Positions already exposed, together with their letters. -/
structure Fixing (α : Type) (d : ℕ) where
  used : Finset (Fin d)
  word : Fin d → α

namespace Fixing

variable (D : Fixing α d)

def read (x : Fin d → α) (j : Fin d) := if j ∈ D.used then D.word j else x j

def add (j : Fin d) (u : α) : Fixing α d := ⟨insert j D.used,Function.update D.word j u⟩

def prob (P : (Fin d → α) → Prop) := chance fun x => P (D.read x)

theorem prob_mono {P Q : (Fin d → α) → Prop} (h : ∀ x, P x → Q x) :
    D.prob P ≤ D.prob Q := chance_mono fun _ => h _

theorem union {s : Finset β} {P : β → (Fin d → α) → Prop} {Q : (Fin d → α) → Prop}
    (h : ∀ x, Q x → ∃ j ∈ s, P j x) :
    D.prob Q ≤ ∑ j ∈ s, D.prob (P j) := by
  exact union_chance (P := fun j x => P j (D.read x)) fun x => h (D.read x)

theorem cover {s : Finset β} {P : β → (Fin d → α) → Prop} {Q : (Fin d → α) → Prop}
    {r : ℝ} (h : ∀ x, Q x → ∃ j ∈ s, P j x)
    (cost : ∀ j ∈ s, D.prob (P j) ≤ r) : D.prob Q ≤ s.card * r :=
  (D.union (P := P) h).trans ((sum_le_sum cost).trans_eq (by rw [sum_const,nsmul_eq_mul]))

omit [Fintype α] in
theorem fixed {j} (hj : j ∈ D.used) (x : Fin d → α) : D.read x j = D.word j :=
  ite_eq_left hj

omit [Fintype α] in
theorem read_add (j : Fin d) (u : α) (x : Fin d → α) :
    (D.add j u).read x = Function.update (D.read x) j u := by
  funext i
  by_cases eq : i = j <;> simp [eq,read,add,Function.update_of_ne]

omit [Fintype α] in
theorem read_update {j} (hj : j ∉ D.used) (u : α) (x : Fin d → α) :
    D.read (Function.update x j u) = Function.update (D.read x) j u := by
  funext i
  by_cases eq : i = j <;> simp [eq,read,hj,Function.update_of_ne]

theorem split [Nonempty α] {j} (hj : j ∉ D.used) (Q : (Fin d → α) → Prop) :
    D.prob Q = 𝔼 u, (D.add j u).prob Q := by
  unfold prob chance
  rw [resample (fun x => bit (Q (D.read x))) j,expect_comm]
  simp only [D.read_update hj,D.read_add]

end Fixing
end
end Designs.Draw
