module

public import OrdinaryDesigns.InjectionSites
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

variable {w : ℕ} {D : Finset (Fin w)} {Z : Finset (Fin n)}

def multiplicity (n t : ℕ) (D : Finset (Fin w)) :=
  n.descFactorial w * D.card.choose t / n.choose t

theorem multiplicity_eq (D : Finset (Fin w)) (e : Y.card = t) :
    multiplicity n t D = (containing D Y).card := by
  subst t
  have le : Y.card ≤ n := by simpa using card_le_univ Y
  rw [multiplicity,← incidence D Y,Nat.mul_div_cancel_left _ (Nat.choose_pos le)]

theorem multiplicity_count (hn : t ≤ n) (D : Finset (Fin w)) :
    n.choose t * multiplicity n t D = n.descFactorial w * D.card.choose t := by
  obtain ⟨Y,_,e⟩ := exists_subset_card_eq (show t ≤ (univ : Finset (Fin n)).card by simpa)
  rw [multiplicity_eq D e,← e,incidence]

theorem multiplicity_pos (hn : w ≤ n) (m : t ≤ D.card) : 0 < multiplicity n t D := by
  have le : D.card ≤ w := by simpa using card_le_univ D
  have h := multiplicity_count (m.trans (le.trans hn)) D
  have p : 0 < n.descFactorial w * D.card.choose t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hn)) (Nat.choose_pos m)
  exact Nat.pos_of_ne_zero fun z => p.ne' (by rw [← h,z,mul_zero])

theorem multiplicity_next (hn : t < n) (D : Finset (Fin w)) :
    (n-t) * multiplicity n (t+1) D = (D.card-t) * multiplicity n t D := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hn.le)
  calc
    _ = (t+1) * (n.choose (t+1) * multiplicity n (t+1) D) := by
      rw [← mul_assoc,← Nat.choose_succ_right_eq]
      ring
    _ = n.descFactorial w * (D.card.choose (t+1) * (t+1)) := by
      rw [multiplicity_count hn]; ring
    _ = (D.card-t)*(n.choose t * multiplicity n t D) := by
      rw [Nat.choose_succ_right_eq,multiplicity_count hn.le]; ring
    _ = _ := by ring

-- Match the equality instance on the abstract trial set in Regular.
local instance (priority := high) embeddingEq (w n : ℕ) : DecidableEq (Fin w ↪ Fin n) :=
  fun i j => Classical.propDecidable (i=j)

theorem containing_two (D : Finset (Fin w)) (a : Y.card = t) (b : Z.card = t)
    (ne : Y ≠ Z) :
    (containing D Y ∩ containing D Z).card ≤ multiplicity n (t+1) D := by
  obtain ⟨x,i,j⟩ := not_subset.mp (show ¬Z ⊆ Y from fun s =>
    ne (eq_of_subset_of_card_le s (a.trans b.symm).le).symm)
  rw [multiplicity_eq D (show (insert x Y).card = t+1 by rw [card_insert_of_notMem j,a])]
  apply card_le_card
  intro f m
  obtain ⟨u,v⟩ := mem_inter.mp m
  exact mem_filter.mpr ⟨mem_univ _,insert_subset ((mem_filter.mp v).2 i) (mem_filter.mp u).2⟩

end
end Designs.Pattern
