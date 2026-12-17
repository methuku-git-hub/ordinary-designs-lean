module

public import OrdinaryDesigns.LocalLemma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Lopsided
open Finset Local Real
open scoped Classical
noncomputable section

variable {α ι : Type} [DecidableEq α] {A : Finset α} {I S T : Finset ι}
  {P : ι → Finset α → Prop} {p : ℝ} {f g : Finset α → Prop}

def Up (a : α) (f : Finset α → Prop) := ∀ D, f D → f (insert a D)
def Down (a : α) (f : Finset α → Prop) := ∀ D, f (insert a D) → f D

def Opposed (A : Finset α) (f g : Finset α → Prop) :=
  ∀ a ∈ A, (Down a f ∨ Down a g) ∧ (Up a f ∨ Up a g)

theorem clamp {a b : α} (h : (Down b f ∨ Down b g) ∧ (Up b f ∨ Up b g)) :
    let F := fun D => f (insert a D)
    let G := fun D => g (insert a D)
    (Down b F ∨ Down b G) ∧ (Up b F ∨ Up b G) := by
  have one {f : Finset α → Prop} (d : Down b f) : Down b (fun D => f (insert a D)) := by
    intro D; simpa only [insert_comm b a] using d (insert a D)
  have two {f : Finset α → Prop} (d : Up b f) : Up b (fun D => f (insert a D)) := by
    intro D; simpa only [insert_comm b a] using d (insert a D)
  exact ⟨h.1.imp one one,h.2.imp two two⟩

theorem sign {a : α} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (d : (Down a f ∨ Down a g) ∧ (Up a f ∨ Up a g)) :
    (pr A p (fun D => f (insert a D)) - pr A p f) *
    (pr A p (fun D => g (insert a D)) - pr A p g) ≤ 0 := by
  have one {f : Finset α → Prop} (h : Down a f) :
      pr A p (fun D => f (insert a D)) - pr A p f ≤ 0 :=
    sub_nonpos.mpr (pr_mono hp hp' fun D _ => h D)
  have two {f : Finset α → Prop} (h : Up a f) :
      0 ≤ pr A p (fun D => f (insert a D)) - pr A p f :=
    sub_nonneg.mpr (pr_mono hp hp' fun D _ => h D)
  rcases d with ⟨q|q,r|r⟩
  · rw [le_antisymm (one q) (two r),zero_mul]
  · exact mul_nonpos_of_nonpos_of_nonneg (one q) (two r)
  · exact mul_nonpos_of_nonneg_of_nonpos (two r) (one q)
  rw [le_antisymm (one q) (two r),mul_zero]

/-- Product correlation with a separate direction at each coordinate. -/
theorem opposite (hp : 0 ≤ p) (hp' : p ≤ 1) (a : Opposed A f g) :
    pr A p (fun D => f D ∧ g D) ≤ pr A p f * pr A p g := by
  induction A using Finset.induction_on generalizing f g with
  | empty => by_cases h : f ∅ <;> simp [h]
  | @insert x A no ih =>
    have b : Opposed A f g := fun i m => a i (mem_insert_of_mem m)
    have c : Opposed A (fun D => f (insert x D)) (fun D => g (insert x D)) :=
      fun i m => clamp (b i m)
    rw [pr_insert no,pr_insert no p f,pr_insert no p g]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih c) hp)).trans
    have e := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sign (A := A) hp hp' (a x (mem_insert_self _ _)))
    linarith only [e]

/-- Coordinates that can create and destroy a bad event, respectively. -/
def Poles (f : Finset α → Prop) (X Y : Finset α) :=
  (∀ a ∉ X, Down a f) ∧ (∀ a ∉ Y, Up a f)

theorem opposed_avoid {X Y : Finset α} {R B : ι → Finset α} (pf : Poles f X Y)
    (uses : ∀ i ∈ I, Poles (P i) (R i) (B i))
    (s : S ⊆ I) (free : ∀ i ∈ S, Disjoint X (B i) ∧ Disjoint Y (R i)) :
    Opposed A f (avoid P S) := by
  intro a _
  constructor
  · by_cases h : a ∈ X
    · exact Or.inr fun D g i m v =>
        g i m ((uses i (s m)).2 a (disjoint_left.mp (free i m).1 h) D v)
    exact Or.inl (pf.1 a h)
  by_cases h : a ∈ Y
  · exact Or.inr fun D g i m v =>
      g i m ((uses i (s m)).1 a (disjoint_left.mp (free i m).2 h) D v)
  exact Or.inl (pf.2 a h)

end
end Designs.Lopsided
