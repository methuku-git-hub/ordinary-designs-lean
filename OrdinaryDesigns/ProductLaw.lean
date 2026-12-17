module

public import OrdinaryDesigns.Binomial
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {α : Type} {A : Finset α} {p : ℝ} {f g : Finset α → Prop}

def pr (A : Finset α) (p : ℝ) (f : Finset α → Prop) : ℝ :=
  ∑ D ∈ A.powerset, if f D then atom p A.card D.card else 0

@[simp] theorem pr_empty (p : ℝ) (f : Finset α → Prop) :
    pr ∅ p f = if f ∅ then 1 else 0 := by simp [pr,atom]

theorem pr_insert [DecidableEq α] {a : α} (ha : a ∉ A) (p : ℝ) (f : Finset α → Prop) :
    pr (insert a A) p f = (1-p) * pr A p f + p * pr A p (fun D => f (insert a D)) := by
  simp only [pr, sum_powerset_insert ha, card_insert_of_notMem ha, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro D hD
    have le := card_le_card (mem_powerset.mp hD)
    split
    · rw [atom, atom, show A.card + 1 - D.card = A.card - D.card + 1 by omega, pow_succ]
      ring
    · simp
  · apply sum_congr rfl
    intro D hD
    have na : a ∉ D := fun h => ha (mem_powerset.mp hD h)
    split
    · rw [atom, atom, card_insert_of_notMem na, pow_succ, Nat.add_sub_add_right]
      ring
    · simp

theorem pr_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (le : ∀ D ⊆ A, f D → g D) :
    pr A p f ≤ pr A p g := by
  apply sum_le_sum
  intro D hD
  have hw : 0 ≤ atom p A.card D.card :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  by_cases h : f D
  · simp [h, le _ (mem_powerset.mp hD) h]
  · simp only [ite_eq_right h]
    split <;> first | assumption | exact le_rfl

theorem pr_congr (eq : ∀ D ⊆ A, f D ↔ g D) : pr A p f = pr A p g := by
  apply sum_congr rfl
  intro D hd
  simp only [eq D (mem_powerset.mp hd)]

@[simp] theorem pr_true (A : Finset α) (p : ℝ) : pr A p (fun _ => True) = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih => rw [pr_insert ha]; simpa only [ih] using
      (show (1-p)*1+p*1 = (1:ℝ) by ring)

@[simp] theorem pr_false (A : Finset α) (p : ℝ) : pr A p (fun _ => False) = 0 := by
  simp [pr]

theorem pr_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset α) (f : Finset α → Prop) :
    0 ≤ pr A p f := (pr_false A p).symm.le.trans (pr_mono hp hp' (fun _ _ h => h.elim))

theorem pr_le_one (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset α) (f : Finset α → Prop) :
    pr A p f ≤ 1 := (pr_mono hp hp' (fun _ _ _ => trivial)).trans_eq (pr_true A p)

theorem pr_split (A : Finset α) (p : ℝ) (f g : Finset α → Prop) :
    pr A p f = pr A p (fun D => f D ∧ g D) + pr A p (fun D => f D ∧ ¬g D) := by
  unfold pr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  by_cases h : g D <;> simp [h]

theorem pr_compl (A : Finset α) (p : ℝ) (f : Finset α → Prop) :
    pr A p (fun D => ¬f D) = 1 - pr A p f := by
  have e := pr_split A p (fun _ => True) f
  simp only [true_and, pr_true] at e
  exact eq_sub_of_add_eq' e.symm

theorem pr_diff {f g : Finset α → Prop} (A : Finset α) (p : ℝ)
    (sub : ∀ D, g D → f D) :
    pr A p (fun D => f D ∧ ¬g D) = pr A p f - pr A p g := by
  have e := pr_split A p f g
  rw [show (fun D => f D ∧ g D) = g from funext fun D => propext
    ⟨And.right, fun h => ⟨sub D h, h⟩⟩] at e
  exact eq_sub_of_add_eq' e.symm

theorem pr_union_le {ι : Type} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset ι)
    (g : ι → Finset α → Prop) (cover : ∀ D ⊆ A, f D → ∃ i ∈ s, g i D) :
    pr A p f ≤ ∑ i ∈ s, pr A p (g i) := by
  unfold pr
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro D hD
  have hw : 0 ≤ atom p A.card D.card :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  have nn (i : ι) (_ : i ∈ s) : 0 ≤ if g i D then atom p A.card D.card else 0 := by
    split <;> first | assumption | exact le_rfl
  split
  next h =>
    obtain ⟨i, hi, yes⟩ := cover D (mem_powerset.mp hD) h
    exact (ite_eq_left yes).symm.le.trans (single_le_sum nn hi)
  next => exact sum_nonneg nn

/-- Disjoint sets of relevant coordinates give exact independence. -/
theorem pr_independent [DecidableEq α] (A : Finset α) (p : ℝ) (f g : Finset α → Prop)
    (sep : ∀ a ∈ A, (∀ D, f (insert a D) ↔ f D) ∨ (∀ D, g (insert a D) ↔ g D)) :
    pr A p (fun D => f D ∧ g D) = pr A p f * pr A p g := by
  induction A using Finset.induction_on generalizing f g with
  | empty => by_cases hf : f ∅ <;> simp [hf]
  | @insert a A ha ih =>
    have rest := fun b (hb : b ∈ A) => sep b (mem_insert_of_mem hb)
    have h1 := ih f g rest
    have h2 := ih (fun D => f (insert a D)) (fun D => g (insert a D)) (by
      intro b hb
      rcases rest b hb with h | h
      · exact Or.inl fun D => by rw [insert_comm]; exact h _
      · exact Or.inr fun D => by rw [insert_comm]; exact h _)
    rw [pr_insert ha, pr_insert ha p f, pr_insert ha p g, h1, h2]
    rcases sep a (mem_insert_self _ _) with h | h
    · rw [show (fun D => f (insert a D)) = f from funext fun D => propext (h D)]
      ring
    · rw [show (fun D => g (insert a D)) = g from funext fun D => propext (h D)]
      ring

/-- Harris inequality for increasing events at arbitrary retention probability. -/
theorem pr_harris [DecidableEq α] (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset α)
    (hf : Monotone f) (hg : Monotone g) :
    pr A p f * pr A p g ≤ pr A p (fun D => f D ∧ g D) := by
  induction A using Finset.induction_on generalizing f g with
  | empty => by_cases h : f ∅ <;> simp [h]
  | @insert a A ha ih =>
    let F := fun D => f (insert a D)
    let G := fun D => g (insert a D)
    have h1 := ih hf hg
    have h2 := ih (f := F) (g := G) (fun _ _ h => hf (insert_subset_insert a h))
      (fun _ _ h => hg (insert_subset_insert a h))
    have hF : pr A p f ≤ pr A p F := pr_mono hp hp' fun D _ => hf (subset_insert _ D)
    have hG : pr A p g ≤ pr A p G := pr_mono hp hp' fun D _ => hg (subset_insert _ D)
    rw [pr_insert ha, pr_insert ha p g, pr_insert ha]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left h2 hp))
    have nn := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
    unfold F G at *
    linarith only [nn]

end
end Designs
