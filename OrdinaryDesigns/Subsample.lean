module

public import OrdinaryDesigns.MarkTrials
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

open Poisson
variable {β : Type} [DecidableEq β] {f : Finset β → Prop} {x : ℝ}

theorem map_trial (v : α ↪ β) (A : Finset α) (p : ℝ) (f : Finset β → Prop) :
    pr (A.map v) p f = pr A p (fun Y => f (Y.map v)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => by_cases h : f ∅ <;> simp [h]
  | @insert i A m ih =>
    have no : v i ∉ A.map v := by simpa
    rw [map_insert,pr_insert no,pr_insert m,ih,ih]
    simp only [map_insert]

theorem down_union (hp : 0 ≤ p) (hs : p ≤ 1) (down : Down f) (A D : Finset β) :
    pr (A ∪ D) p f ≤ pr D p f := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A m ih =>
    rw [insert_union]
    by_cases b : x ∈ A ∪ D
    · rwa [insert_eq_of_mem b]
    rw [pr_insert b]
    have le : pr (A ∪ D) p (fun Y => f (insert x Y)) ≤ pr (A ∪ D) p f :=
      pr_mono hp hs fun Y _ => down (subset_insert x Y)
    linarith only [ih,mul_le_mul_of_nonneg_left le hp]

def findSample (v : α ↪ β) (F : Finset α → Prop) (D : Finset β) :=
  ∃ S : Finset α, S.map v ⊆ D ∧ F S

theorem subsample [Fintype α] [Fintype β] [Nonempty β]
    (v : α ↪ β) (F : Finset α → Prop) (m : ℕ)
    (hp : 0 ≤ p) (le : p ≤ tick x) (xp : 0 ≤ x) :
    Draw.chance (fun y : Fin m → β => ¬findSample v F (univ.image y)) ≤
      pr univ p (fun S => ¬F S) + extra (Fintype.card β) m 2 x := by
  let fail := fun D => ¬findSample v F D
  have down : Down fail := fun _ _ sub h ⟨S,i,a⟩ => h ⟨S,i.trans sub,a⟩
  have l := one_row (Function.Embedding.refl β) (by norm_num : (1:ℝ) ≤ 2) m down xp
  have eq : (univ : Finset β).image (Function.Embedding.refl β) = univ := by
    ext; simp
  rw [eq] at l
  apply l.trans
  apply add_le_add_left
  apply le_trans (down_rate hp le (tick_le _) _ down)
  have b := down_union hp (le.trans (tick_le _)) down univ (univ.map v)
  rw [union_eq_left.mpr (subset_univ _),map_trial] at b
  exact b.trans (pr_mono hp (le.trans (tick_le _)) fun S _ h m => h ⟨S,Subset.refl _,m⟩)

end
end Designs.Pattern
