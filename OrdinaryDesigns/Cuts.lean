module

public import OrdinaryDesigns.Checks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h l d v : ℕ} {a : Schedule h} {E : Family n t}
    {F : Family n k} {x y : History n k}

def prior (a : Schedule h) (i : Stage a) :=
  ∑ j ∈ univ.filter (· < i), step a j

theorem level_eq (a : Schedule h) (i : Stage a) :
    level a i = prior a i + step a i := by
  have eq : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [level, ← sum_filter, eq, sum_insert (by simp), Nat.add_comm]
  rfl

theorem level_bounds (a : Schedule h) (i : Stage a) : 1 ≤ level a i ∧ level a i ≤ h := by
  constructor
  · rw [level_eq]
    exact (step_pos a i).trans (Nat.le_add_left _ _)
  rw [level, ← sum_filter]
  exact (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (sum_step_le a)

theorem level_mono (a : Schedule h) : Monotone (level a) := by
  intro i j ij
  simp only [level, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Subset.refl _) |>.trans (show univ.filter (· ≤ i) ⊆
      univ.filter (· ≤ j) from fun _ h =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans ij⟩)) (fun _ _ _ => Nat.zero_le _)

/-- The observed part of the process. Each set contains only allowed
blocks meeting at least one exceptional row. -/
def trace (E : Family n t) (F : Family n k) (x : History n k) (j : ℕ) :=
  (through F x j).filter fun T => ∃ e ∈ E, e.val ⊆ T.val

theorem trace_mono (E : Family n t) (F : Family n k) (x : History n k) {i j : ℕ} (ij : i ≤ j) :
    trace E F x i ⊆ trace E F x j := filter_subset_filter _ (through_mono F x ij)

theorem trace_degree {e : Face n t} (he : e ∈ E) (F : Family n k) (x : History n k) (j : ℕ) :
    degree (trace E F x j) e.val = degree (through F x j) e.val := by
  apply congrArg Finset.card
  ext T
  simp only [trace, mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,e,he,h.2⟩,h.2⟩⟩

theorem trace_congr (E : Family n t) (F : Family n k) {i j : ℕ}
    (eq : x.take j = y.take j) (le : i ≤ j) : trace E F x i = trace E F y i := by
  have e := congrArg (List.take i) eq
  simp only [List.take_take,min_eq_left le] at e
  rw [trace,trace,through,through,H,H,e]

abbrev Stream (n k : ℕ) := ℕ → Family n k

def ready (E : Family n t) (G : Stream n k) (v j : ℕ) : Prop :=
  ∀ e ∈ E, v ≤ degree (G j) e.val

def cut (E : Family n t) (G : Stream n k) (v : ℕ) : ℕ :=
  if p : ∃ j, ready E G v j then Nat.find p else 0

theorem cut_ready {G : Stream n k} (p : ready E G v d) :
    ready E G v (cut E G v) ∧ cut E G v ≤ d ∧ ∀ j < cut E G v, ¬ ready E G v j := by
  have ex : ∃ j, ready E G v j := ⟨_,p⟩
  rw [cut, dite_eq_left ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex p,fun _ => Nat.find_min ex⟩

theorem cut_congr {G G' : Stream n k} (p : ready E G v d)
    (eq : ∀ j ≤ cut E G v, G' j = G j) : cut E G' v = cut E G v := by
  have r : ready E G' v (cut E G v) := by
    unfold ready; rw [eq _ le_rfl]; exact (cut_ready p).1
  have le := (cut_ready r).2.1
  refine le.antisymm (le_of_not_gt fun lt => (cut_ready p).2.2 _ lt ?_)
  unfold ready; rw [← eq _ le]; exact (cut_ready r).1

/-- Both endpoint tests are observable. -/
structure Ends (h l d : ℕ) (E : Family n t) (G : Stream n k) : Prop where
  left : ∃ e ∈ E, degree (G l) e.val = 0
  right : ready E G h d

variable {G : Stream n k}

theorem Ends.top (c : Ends h l d E G) (i : Stage a) : ready E G (level a i) d :=
  fun e he => (level_bounds a i).2.trans (c.right e he)

theorem Ends.mono (c : Ends h l d E G) (a : Schedule h) :
    Monotone fun i => cut E G (level a i) := by
  intro i j ij
  have r := (cut_ready (c.top j)).1
  exact (cut_ready (show ready E G (level a i) (cut E G (level a j))
    from fun e he => (level_mono a ij).trans (r e he))).2.1

theorem Ends.after (c : Ends h l d E (trace E F x)) (i : Stage a) :
    l < cut E (trace E F x) (level a i) := by
  obtain ⟨e,he,z⟩ := c.left
  refine lt_of_not_ge fun le => ?_
  have big := ((level_bounds a i).1.trans ((cut_ready (c.top i)).1 e he)).trans
    (degree_mono (trace_mono E F x le) _)
  omega

theorem Ends.early (c : Ends h l d E (trace E F x)) (i : Stage a) :
    ∀ j < cut E (trace E F x) (level a i), ¬ MinDegree t (level a i) (through F x j) := by
  intro j hj full
  apply (cut_ready (c.top i)).2.2 j hj
  intro e he
  rw [trace_degree he]
  exact full e

end
end Designs.Draw
