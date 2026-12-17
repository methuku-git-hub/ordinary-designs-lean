module

public import OrdinaryDesigns.Regular
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

def rows (t : ℕ) (u : ι → Face n k) (i : ι) : Family n t :=
  univ.filter fun v => v.val ⊆ (u i).val

def zone (E : Finset ι) (u : ι → Face n k) (W : Family n t) :=
  W.biUnion (star E u)

def neighbors (t : ℕ) (E : Finset ι) (u : ι → Face n k) (i : ι) :=
  zone E u (rows t u i)

theorem num_rows (t : ℕ) (u : ι → Face n k) (i : ι) :
    (rows t u i).card = b k t := Thin.touches_all (u i)

theorem mem_rows : v ∈ rows t u i ↔ v.val ⊆ (u i).val := by simp [rows]

theorem mem_star : i ∈ star E u v ↔ i ∈ E ∧ v ∈ rows t u i := by
  simp only [Repair.star,mem_filter,mem_rows]

theorem mem_zone : i ∈ zone E u W ↔ i ∈ E ∧ ∃ v ∈ W, v ∈ rows t u i := by
  constructor
  · intro h
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp h
    exact ⟨(mem_star.mp hi).1,v,hv,(mem_star.mp hi).2⟩
  rintro ⟨hi,v,hv,h⟩
  exact mem_biUnion.mpr ⟨v,hv,mem_star.mpr ⟨hi,h⟩⟩

theorem zone_sub (E : Finset ι) (u : ι → Face n k) (W : Family n t) :
    zone E u W ⊆ E := fun _ h => (mem_zone.mp h).1

theorem zone_mono {W' : Family n t} (sub : W ⊆ W') : zone E u W ⊆ zone E u W' :=
  fun i h => by
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨v,sub hv,hi⟩

theorem symmetry (hi : i ∈ E) (h : j ∈ neighbors t E u i) : i ∈ neighbors t E u j := by
  obtain ⟨_,v,hv,hj⟩ := mem_zone.mp h
  exact mem_zone.mpr ⟨hi,v,hj,hv⟩

theorem legal_rows (reg : Regular C ε D G F X E u) (hi : i ∈ E) : rows t u i ⊆ G :=
  fun _ h => (mem_filter.mp (reg.good i hi)).2.2 _ (mem_rows.mp h)

theorem zone_incidence (E : Finset ι) (u : ι → Face n k) (W : Family n t) :
    ∑ v ∈ W, (star E u v).card ≤ (zone E u W).card * b k t := by
  have row (v) (hv : v ∈ W) : star E u v = (zone E u W).filter fun i => v ∈ rows t u i := by
    ext i
    rw [mem_filter,mem_star]
    exact ⟨fun ⟨he,h⟩ => ⟨mem_zone.mpr ⟨he,v,hv,h⟩,h⟩,
      fun ⟨hz,h⟩ => ⟨(mem_zone.mp hz).1,h⟩⟩
  rw [sum_congr rfl (fun v hv => congrArg Finset.card (row v hv))]
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ zone E u W, b k t) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [← card_filter]
    exact (card_le_card (show (W.filter fun v => v ∈ rows t u i) ⊆ rows t u i from fun _ h => (mem_filter.mp h).2)).trans_eq (num_rows t u i)
  rw [sum_const,Nat.nsmul_eq_mul]

end
end Designs.Round
