module

public import OrdinaryDesigns.Lists
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t h m J K : ℕ} {a : Schedule h}

theorem ban_congr (F : Family n k) {D D' : Stage a → Family n k} {i : Stage a}
    (eq : ∀ j < i, D j = D' j) : ban F D i = ban F D' i := by
  unfold ban
  exact congrArg (F ∪ ·) (biUnion_congr rfl fun j hj => eq j (mem_filter.mp hj).2)

variable (F : Family n k) (P : Stage a → Set (Family n k))
    (S : Stage a → Family n k) (x : Stage a → Lists n k t m)

/-- Run the deterministic selectors recursively, using only earlier outputs. -/
def run : Stage a → Family n k :=
  wellFounded_lt.fix (C := fun _ : Stage a => Family n k) fun i recD =>
    select (step a i) (P i) (S i)
      (ban F (fun j => if hj : j < i then recD j hj else ∅) i) (x i)

theorem run_eq (i : Stage a) :
    run F P S x i = select (step a i) (P i) (S i) (ban F (run F P S x) i) (x i) := by
  conv => lhs; unfold run; rw [WellFounded.fix_eq]
  congr 1
  exact ban_congr F fun j hj => by rw [dite_eq_left hj]; rfl

theorem run_congr {S' : Stage a → Family n k} {x' : Stage a → Lists n k t m}
    (i : Stage a) (hs : ∀ j ≤ i, S j = S' j) (hx : ∀ j ≤ i, x j = x' j) :
    run F P S x i = run F P S' x' i := by
  induction i using (wellFounded_lt (α := Stage a)).induction with
  | h i ih =>
    rw [run_eq, run_eq F P S' x', hs i le_rfl, hx i le_rfl]
    have eq : ban F (run F P S x) i = ban F (run F P S' x') i := by
      apply ban_congr
      exact fun j lt => ih j lt (fun l hl => hs l (hl.trans lt.le))
        (fun l hl => hx l (hl.trans lt.le))
    rw [eq]

/-- The accumulated designs have exactly the cumulative index. -/
theorem cumulative_degree (D : Stage a → Family n k)
    (pair : Pairwise fun i j => Disjoint (D i) (D j))
    (des : ∀ i, IsDesign t (step a i) (D i)) (i : Stage a) (e : Face n t) :
    degree ((univ.filter (· ≤ i)).biUnion D) e.val = level a i := by
  unfold degree level
  rw [filter_biUnion, ← sum_filter]
  have hd : (↑(univ.filter (· ≤ i)) : Set (Stage a)).PairwiseDisjoint
      (fun j => (D j).filter fun U => e.val ⊆ U.val) := by
    intro j _ l _ ne
    exact (pair ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [card_biUnion hd]
  exact sum_congr rfl fun j _ => (des j).2 e

/-- The one-sided information about the stopping ranks is sufficient. -/
theorem certify_ranks {w : History n k} {r : Stage a → ℕ} (D : Stage a → Family n k)
    (early : ∀ i, ∀ j < r i, ¬ MinDegree t (level a i) (H w j))
    (mon : Monotone r) (fin : ∀ i, r i ≤ w.length)
    (pair : Pairwise fun i j => Disjoint (D i) (D j))
    (des : ∀ i, IsDesign t (step a i) (D i))
    (sub : ∀ i, D i ⊆ H w (r i)) (i : Stage a) : Tau t (level a i) w (r i) := by
  refine ⟨fin i, ?_, early i⟩
  intro e
  have hu : (univ.filter (· ≤ i)).biUnion D ⊆ H w (r i) :=
    biUnion_subset.mpr fun j hj => (sub j).trans (H_mono w (mon (mem_filter.mp hj).2))
  exact (cumulative_degree D pair des i e).ge.trans (degree_mono hu e.val)

def BadStep (J K : ℕ) (i : Stage a) : Prop :=
  let R := ban F (run F P S x) i
  SeedBounds t (step a i) J K (S i) R ∧ x i ∈ failures t m (step a i) (P i) (S i) R

/-- Section 4.3. The inputs to Lemma 4 are checked afresh after each success. -/
theorem run_completes {E : Family n t} {w : History n k} {r : Stage a → ℕ}
    (prep : Prepared t J K a F S E w r) (hf : J * K * delta t F ≤ B n k t)
    (size : J * K * h ≤ B n k t) (good : ∀ i, ¬ BadStep F P S x J K i)
    (i : Stage a) :
    Completes (step a i) (P i) (S i) (ban F (run F P S x) i) (x i) (run F P S x i) := by
  induction i using (wellFounded_lt (α := Stage a)).induction with
  | h i ih =>
    have seed := next_seed (D := run F P S x) (i := i) prep hf size
      (fun j hj => ⟨(ih j hj).1, (ih j hj).2.1⟩)
    have ok : x i ∉ failures t m (step a i) (P i) (S i) (ban F (run F P S x) i) :=
      fun bad => good i ⟨seed, bad⟩
    exact (run_eq F P S x i).symm ▸ select_ok ok

theorem run_disjoint
    (ok : ∀ i, Completes (step a i) (P i) (S i) (ban F (run F P S x) i)
      (x i) (run F P S x i)) :
    Pairwise fun i j => Disjoint (run F P S x i) (run F P S x j) := by
  have lt (i j : Stage a) (hij : i < j) : Disjoint (run F P S x j) (run F P S x i) := by
    have hd := (disjoint_union_right.mp (ok j).2.2.2.1).2
    exact (disjoint_biUnion_right _ _ _).mp hd i (mem_filter.mpr ⟨mem_univ _, hij⟩)
  intro i j ne
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · exact (lt i j hlt).symm
  · exact lt j i hgt

variable {F P S x}

/-- Replaying the observations on the shorter prefix gives the same
earlier inputs. No dependence on later observations is permitted. -/
def Replay (a : Schedule h) (m t : ℕ) (w : History n k) (r : Stage a → ℕ)
    (seeds : History n k → Stage a → Family n k)
    (arrays : History n k → Stage a → Lists n k t m) : Prop :=
  ∀ i, ∀ j ≤ i, seeds (w.take (r i)) j = seeds w j ∧ arrays (w.take (r i)) j = arrays w j

def rules (F : Family n k) (P : Stage a → Set (Family n k))
    (seeds : History n k → Stage a → Family n k)
    (arrays : History n k → Stage a → Lists n k t m) : Rules n k a :=
  fun i w => run F P (seeds w) (arrays w) i

theorem success_of_replay {E : Family n t} {w : History n k} {r : Stage a → ℕ}
    {seeds : History n k → Stage a → Family n k}
    {arrays : History n k → Stage a → Lists n k t m}
    (prep : Prepared t J K a F (seeds w) E w r)
    (use : ∀ i, Usable F E (arrays w i) (H w (r i)))
    (replay : Replay a m t w r seeds arrays)
    (hf : J * K * delta t F ≤ B n k t) (size : J * K * h ≤ B n k t)
    (good : ∀ i, ¬ BadStep F P (seeds w) (arrays w) J K i) :
    Success t a (fun i => ContainsPacking (P i)) (rules F P seeds arrays) w := by
  let D := run F P (seeds w) (arrays w)
  have ok := run_completes F P (seeds w) (arrays w) prep hf size good
  have pair := run_disjoint F P _ _ ok
  have sub (i : Stage a) : D i ⊆ H w (r i) :=
    completion_available (ok i) subset_union_left (prep.full i) (prep.available i) (use i)
  have eq : (fun i => rules F P seeds arrays i (w.take (r i))) = D :=
    funext fun i => run_congr F P _ _ i (fun j hj => (replay i j hj).1)
      (fun j hj => (replay i j hj).2)
  refine ⟨r, certify_ranks D prep.early prep.increasing prep.finite pair
    (fun i => (ok i).1) sub, ?_⟩
  rw [eq]
  exact ⟨fun i => ⟨(ok i).1, sub i, (ok i).2.2.1⟩, pair⟩

end
end Designs
