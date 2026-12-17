module

public import OrdinaryDesigns.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [Fintype α] [Nonempty α] {d : ℕ}

omit [Nonempty α] in
theorem chance_bit {P : α → Prop} {Q : α → Prop} {c : ℝ}
    (bd : ∀ x, bit (P x) ≤ bit (Q x) * c) :
    chance P ≤ chance Q * c := by
  rw [chance,chance,expect_mul]
  exact expect_le_expect fun x _ => bd x

namespace Fixing
variable {D : Fixing α d} {j : Fin d} {r : ℝ} {A : α → Prop}
    {P : α → (Fin d → α) → Prop}

theorem fresh (hj : j ∉ D.used) (_hr : 0 ≤ r)
    (cost : ∀ u, A u → (D.add j u).prob (P u) ≤ r) :
    D.prob (fun x => A (x j) ∧ P (x j) x) ≤ chance A * r := by
  rw [D.split hj,chance,expect_mul]
  apply expect_le_expect
  intro u _
  have atj (x : Fin d → α) : (D.add j u).read x j = u := by simp [read_add]
  by_cases h : A u
  · rw [bit_yes h,one_mul]
    apply le_trans _ (cost u h)
    exact chance_mono fun x hx => by simpa only [atj] using hx.2
  simp only [prob,chance,atj,h,false_and,bit_no (not_false),expect_const_zero,zero_mul]
  exact le_rfl

omit [Nonempty α] in
theorem old (hj : j ∈ D.used) (hr : 0 ≤ r)
    (cost : ∀ u, A u → D.prob (P u) ≤ r) :
    D.prob (fun x => A (x j) ∧ P (x j) x) ≤ r := by
  by_cases h : A (D.word j)
  · apply le_trans _ (cost _ h)
    exact chance_mono fun x hx => by simpa only [D.fixed hj] using hx.2
  simp only [prob,chance,D.fixed hj,h,false_and,bit_no not_false,expect_const_zero]
  exact hr

/-- A search for one incident draw. A previously exposed position costs
one. A new one costs only the one-letter probability. -/
theorem probe (D : Fixing α d) {Q : (Fin d → α) → Prop}
    (find : ∀ x, Q x → ∃ j, A (x j) ∧ P (x j) x)
    (hr : 0 ≤ r)
    (cost : ∀ u, A u → ∀ D' : Fixing α d, D'.used.card ≤ D.used.card+1 → D'.prob (P u) ≤ r) :
    D.prob Q ≤ (D.used.card + (d : ℝ) * chance A) * r := by
  have b := D.union (s := univ) (P := fun j x => A (x j) ∧ P (x j) x)
    (fun x hx => let ⟨j,hj⟩ := find x hx; ⟨j,mem_univ _,hj⟩)
  apply b.trans
  have one (j : Fin d) (_ : j ∈ univ) :
      D.prob (fun x => A (x j) ∧ P (x j) x) ≤
        (if j ∈ D.used then r else 0) + chance A * r := by
    by_cases hj : j ∈ D.used
    · rw [ite_eq_left hj]
      exact (old hj hr (fun u hu => cost u hu D (Nat.le_succ _))).trans
        (le_add_of_nonneg_right (mul_nonneg (chance_nonneg _) hr))
    rw [ite_eq_right hj,zero_add]
    exact fresh hj hr (fun u hu => cost u hu _ (card_insert_le _ _))
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Conditioning on one genuinely new draw. The remaining event may
depend on the position chosen. -/
theorem first_new (D : Fixing α d) {Q : (Fin d → α) → Prop}
    {R : Fin d → (Fin d → α) → Prop}
    (find : ∀ x, Q x → ∃ j ∉ D.used, A (x j) ∧ R j x)
    (hr : 0 ≤ r)
    (cost : ∀ j ∉ D.used, ∀ u, A u → (D.add j u).prob (R j) ≤ r) :
    D.prob Q ≤ (d : ℝ) * chance A * r := by
  let S := univ \ D.used
  have sub : S.card ≤ d := by simpa using (card_le_card (sdiff_subset (t := D.used)
    (s := (univ : Finset (Fin d)))))
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub)
    (mul_nonneg (chance_nonneg _) hr))
  apply D.cover (P := fun j x => A (x j) ∧ R j x)
  · intro x hx
    obtain ⟨j,hj,p⟩ := find x hx
    exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,p⟩
  exact fun j hj => fresh (P := fun _ => R j) (mem_sdiff.mp hj).2 hr (cost j (mem_sdiff.mp hj).2)

end Fixing
end
end Designs.Draw
