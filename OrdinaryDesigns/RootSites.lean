module

public import OrdinaryDesigns.PatternDeviation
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

variable {t h b : ℕ} {H : α → Finset (Fin n)} {G : Family n t}
  {U Y : Finset (Fin n)} {S : Finset (Finset (Fin n))} {x : Fin n} {u ρ : ℝ}

def sites (A : Finset α) (H : α → Finset (Fin n)) (Y : Finset (Fin n)) :=
  A.filter fun i => Y ⊆ H i

def sample (t : ℕ) (H : α → Finset (Fin n)) (X : Finset α) :=
  univ.filter fun e : Face n t => ∃ i ∈ X, e.val ⊆ H i

def valid (t : ℕ) (U : Finset (Fin n)) (S : Finset (Finset (Fin n))) :=
  ∀ Y ∈ S, Y ⊆ U ∧ Y.card+1 = t

def fresh (U : Finset (Fin n)) := (univ : Finset (Fin n)) \ U

def extensions (G : Family n t) (U : Finset (Fin n)) (S : Finset (Finset (Fin n))) :=
  (fresh U).filter fun x => ∀ Y ∈ S, insert x Y ∈ G.image Subtype.val

def rates (A : Finset α) (H : α → Finset (Fin n)) (x : Fin n) (Y : Finset (Fin n)) :=
  sites A H (insert x Y)

structure Regular (A : Finset α) (H : α → Finset (Fin n)) (t h : ℕ)
    (p s ρ : ℝ) : Prop where
  bound : ∀ i ∈ A, (H i).card ≤ h
  prob : ∀ Y, Y.card = t → pr A p (meet (sites A H Y)) = s
  mean : ∀ Y, Y.card = t → p*((sites A H Y).card:ℝ) ≤ 1
  shared : ∀ Y Z, Y.card = t → Z.card = t → Y ≠ Z →
    p*((sites A H Y ∩ sites A H Z).card:ℝ) ≤ ρ

theorem valid.size (v : valid t U S) (m : x ∈ fresh U) (i : Y ∈ S) :
    (insert x Y).card = t := by
  obtain ⟨s,e⟩ := v Y i
  rw [card_insert_of_notMem (fun a => (mem_sdiff.mp m).2 (s a)),e]

theorem valid.distinct (v : valid t U S) (m : x ∈ fresh U)
    {Z : Finset (Fin n)} (i : Y ∈ S) (j : Z ∈ S) (ne : Y ≠ Z) :
    insert x Y ≠ insert x Z := by
  intro a
  have e := congrArg (fun W : Finset (Fin n) => W.erase x) a
  have no (W) (h : W ∈ S) : x ∉ W := fun b => (mem_sdiff.mp m).2 ((v _ h).1 b)
  exact ne (by simpa only [erase_insert (no _ i),erase_insert (no _ j)] using e)

theorem valid.card (v : valid t U S) : S.card ≤ 2^U.card := by
  rw [← card_powerset]
  exact card_le_card fun i m => mem_powerset.mpr (v i m).1

theorem valid.count {X : Finset α} (v : valid t U S) (sub : X ⊆ A)
    (H : α → Finset (Fin n)) :
    count (fresh U) (fun x => allHit (rates A H x) S) X =
      (extensions (sample t H X) U S).card := by
  rw [count_eq]
  congr 2
  ext x
  simp only [extensions,mem_filter]
  refine and_congr_right fun m => ?_
  constructor
  · intro h Y i
    obtain ⟨j,b,d⟩ := h Y i
    exact mem_image.mpr ⟨⟨_,v.size m i⟩,mem_filter.mpr
      ⟨mem_univ _,j,d,(mem_filter.mp b).2⟩,rfl⟩
  intro a Y i
  obtain ⟨y,b,e⟩ := mem_image.mp (a Y i)
  obtain ⟨j,d,q⟩ := (mem_filter.mp b).2
  exact ⟨j,mem_filter.mpr ⟨sub d,e ▸ q⟩,d⟩

end
end Designs.Pattern
