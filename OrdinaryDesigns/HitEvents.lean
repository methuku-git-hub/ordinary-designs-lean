module

public import OrdinaryDesigns.PatternTail
public import OrdinaryDesigns.Arrival
public import OrdinaryDesigns.Marginal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

def meet (T D : Finset α) := ∃ x ∈ T, x ∈ D

def allHit (V : ι → Finset α) (I : Finset ι) (D : Finset α) :=
  ∀ i ∈ I, meet (V i) D

theorem meet_insert {x : α} {T : Finset α} (h : x ∉ T) (D : Finset α) :
    meet T (insert x D) ↔ meet T D := by
  unfold meet
  simp only [mem_insert]
  exact ⟨fun ⟨y,a,b⟩ => ⟨y,a,b.resolve_left (fun eq => h (eq ▸ a))⟩,
    fun ⟨y,a,b⟩ => ⟨y,a,.inr b⟩⟩

theorem hit_mono (V : ι → Finset α) (I : Finset ι) : Monotone (allHit V I) := by
  intro S T sub m i h
  obtain ⟨x,a,b⟩ := m i h
  exact ⟨x,a,sub b⟩

theorem hit_insert (V : ι → Finset α) (I : Finset ι) (i : ι) :
    allHit V (insert i I) = fun D => meet (V i) D ∧ allHit V I D := by
  funext D; simp [allHit]

theorem meet_chance {T : Finset α} (p : ℝ) (sub : T ⊆ A) :
    pr A p (meet T) = 1 - (1-p)^T.card := by
  have eq : (fun D => ¬meet T D) = fun D : Finset α => (D.filter (· ∈ T)).card = 0 := by
    funext D
    rw [card_eq_zero,filter_eq_empty_iff]
    exact propext ⟨fun h x m n => h ⟨x,n,m⟩,fun h ⟨x,m,n⟩ => h n m⟩
  have t := pr_compl A p (meet T)
  rw [eq,pr_none,show A.filter (· ∈ T) = T from by ext; simp; grind] at t
  linarith

theorem meet_rate {T : Finset α} {x : ℝ} (sub : T ⊆ A) (eq : T.card*p = x) :
    pr A (Poisson.tick p) (meet T) = Poisson.tick x := by
  rw [meet_chance _ sub,Poisson.tick,sub_sub_cancel,← Real.exp_nat_mul,
    mul_neg,eq,Poisson.tick]

theorem meet_le {T : Finset α} (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : T ⊆ A) :
    pr A p (meet T) ≤ p*T.card := by
  refine (pr_union_le hp hp' T (fun i D => i ∈ D) (fun _ _ h => h)).trans_eq ?_
  rw [sum_congr rfl (fun i h => Round.present p (sub h)),sum_const,nsmul_eq_mul,mul_comm]

theorem hit_low (hp : 0 ≤ p) (hp' : p ≤ 1) (sp : 0 ≤ s)
    (site : ∀ i ∈ I, s ≤ pr A p (meet (V i))) : s^I.card ≤ pr A p (allHit V I) := by
  induction I using Finset.induction_on with
  | empty => simp [show allHit V ∅ = fun _ => True by funext D; simp [allHit]]
  | @insert i I no ih =>
    rw [hit_insert,card_insert_of_notMem no,pow_succ']
    have mono : Monotone (meet (V i)) := fun _ _ sub ⟨x,m,b⟩ => ⟨x,m,sub b⟩
    exact (mul_le_mul (site i (mem_insert_self _ _))
      (ih (fun j h => site j (mem_insert_of_mem h))) (pow_nonneg sp _) (pr_nonneg hp hp' _ _)).trans
        (pr_harris hp hp' A mono (hit_mono V I))

end
end Designs.Pattern
