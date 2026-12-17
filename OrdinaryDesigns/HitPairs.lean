module

public import OrdinaryDesigns.HitEvents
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

variable {i : ι} {T : Finset α}

theorem meet_product (dis : Disjoint T (I.biUnion V)) :
    pr A p (fun D => meet T D ∧ allHit V I D) = pr A p (meet T)*pr A p (allHit V I) := by
  apply pr_independent
  intro x _
  by_cases b : x ∈ T
  · right
    intro D
    have h (j) (m : j ∈ I) : x ∉ V j := fun u =>
      disjoint_left.mp dis b (mem_biUnion.mpr ⟨j,m,u⟩)
    exact ⟨fun f j m => (meet_insert (h j m) D).mp (f j m),
      fun f j m => (meet_insert (h j m) D).mpr (f j m)⟩
  exact Or.inl (meet_insert b)

/-- Discarding the shared trials of one request makes that request
independent of all the others. -/
theorem hit_step (hp : 0 ≤ p) (hp' : p ≤ 1) (sub : V i ⊆ A)
    (few : ∀ j ∈ I, p*((V i ∩ V j).card:ℝ) ≤ δ) :
    pr A p (allHit V (insert i I)) ≤
      pr A p (meet (V i))*pr A p (allHit V I) + I.card*δ := by
  let T := V i \ I.biUnion V
  rw [pr_split A p _ (meet T)]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (show pr A p (meet T) ≤ pr A p (meet (V i)) from
        pr_mono hp hp' (fun _ _ ⟨x,u,v⟩ => ⟨x,(mem_sdiff.mp u).1,v⟩)) (pr_nonneg hp hp' _ _))
    rw [← meet_product sdiff_disjoint,hit_insert]
    exact pr_mono hp hp' fun _ _ h => ⟨h.2,h.1.2⟩
  apply le_trans (pr_union_le hp hp' I (fun j => meet (V i ∩ V j)) ?_)
  · refine (sum_le_sum fun j m => (meet_le hp hp' (inter_subset_left.trans sub)).trans
      (few j m)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  intro D _ h
  obtain ⟨x,a,b⟩ := h.1 i (mem_insert_self _ _)
  have s : x ∈ I.biUnion V := by_contra fun u => h.2 ⟨x,mem_sdiff.mpr ⟨a,u⟩,b⟩
  obtain ⟨j,m,l⟩ := mem_biUnion.mp s
  exact ⟨j,m,x,mem_inter.mpr ⟨a,l⟩,b⟩

theorem hit_high (hp : 0 ≤ p) (hp' : p ≤ 1) (sp : 0 ≤ s) (ss : s ≤ 1) (dp : 0 ≤ δ)
    (sub : ∀ i ∈ I, V i ⊆ A) (site : ∀ i ∈ I, pr A p (meet (V i)) ≤ s)
    (few : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p*((V i ∩ V j).card:ℝ) ≤ δ) :
    pr A p (allHit V I) ≤ s^I.card + I.card^2*δ := by
  induction I using Finset.induction_on with
  | empty => simp [show allHit V ∅ = fun _ => True by funext D; simp [allHit]]
  | @insert i I no ih =>
    have m := mem_insert_self i I
    have b := ih (fun j h => sub j (mem_insert_of_mem h))
      (fun j h => site j (mem_insert_of_mem h))
      (fun j h k v => few j (mem_insert_of_mem h) k (mem_insert_of_mem v))
    apply le_trans (hit_step hp hp' (sub i m)
      (fun j h => few i m j (mem_insert_of_mem h) (fun e => no (e ▸ h))))
    apply le_trans (add_le_add_left (mul_le_mul (site _ m) b
      (pr_nonneg hp hp' _ _) sp) _)
    rw [card_insert_of_notMem no,pow_succ' s,Nat.cast_add,Nat.cast_one]
    have z := mul_le_of_le_one_left (show 0 ≤ (I.card:ℝ)^2*δ by positivity) ss
    nlinarith only [z,dp,mul_nonneg (Nat.cast_nonneg (I.card) : (0:ℝ) ≤ _) dp]

end
end Designs.Pattern
