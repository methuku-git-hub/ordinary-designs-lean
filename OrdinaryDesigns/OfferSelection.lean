module

public import OrdinaryDesigns.OfferDensity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

def neighbors (t : ℕ) (f : Fin w ↪ Fin n) :=
  (throughSome w (copies t f)).erase f

def keep (G : Family n t) (F : Family n k) (X : Finset (Fin w ↪ Fin n)) :=
  isolated (unfit w G F) (neighbors t) X

theorem keep_sub : keep G F X ⊆ X := filter_subset _ _

theorem keep_clean (i : ↥(keep G F X)) (B : Face w k) : place i.val k B ∉ F := by
  intro h
  have bad : i.val ∈ throughSome w F := through_iff.mpr ⟨_,h,by
    rw [copies_eq]; exact mem_map.mpr ⟨B,mem_univ _,rfl⟩⟩
  exact (mem_filter.mp i.property).2.1 (mem_union_right _ bad)

theorem keep_inside (i : ↥(keep G F X)) : copies t i.val ⊆ G := by
  intro e h
  by_contra b
  have bad : i.val ∈ throughSome w (univ \ G) :=
    through_iff.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,b⟩,h⟩
  exact (mem_filter.mp i.property).2.1 (mem_union_left _ bad)

theorem keep_apart (i j : ↥(keep G F X)) (ne : i ≠ j) :
    Disjoint (placed (fun i : ↥(keep G F X) => i.val) t i)
      (placed (fun i : ↥(keep G F X) => i.val) t j) := by
  have v : Disjoint (copies t i.val) (copies t j.val) := by
    apply disjoint_left.mpr
    intro e m b
    exact (mem_filter.mp i.property).2.2 ⟨j.val,mem_erase.mpr
      ⟨fun eq => ne (Subtype.ext eq.symm),through_iff.mpr ⟨e,m,b⟩⟩,keep_sub j.property⟩
  rw [copies_eq,copies_eq] at v
  exact v

theorem full_rate (hn : w ≤ n) (size : t ≤ U.card) (sp : 0 ≤ s) (tp : 0 < θ) :
    sampleRate n t U s θ*multiplicity n t (univ : Finset (Fin w)) ≤ 2^w*(s/θ) := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mult_comparison hn size).2)
    (div_nonneg (rate_nonneg n t U sp) tp.le))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (rate_bound hn size s) tp.le)
    (by positivity)

theorem neighbor_bound (hn : w ≤ n) (size : t ≤ U.card) (sp : 0 ≤ s) (tp : 0 < θ)
    (f : Fin w ↪ Fin n) :
    sampleRate n t U s θ * (neighbors t f).card ≤ 2^w*(2^w*(s/θ)) := by
  have sz : (copies t f).card ≤ 2^w := by
    rw [copies,tile_size,points,card_map,card_univ,Fintype.card_fin]
    exact Nat.choose_le_two_pow _ _
  have b := ((card_le_card (erase_subset f _)).trans (through_count w (copies t f))).trans
    (Nat.mul_le_mul_right _ sz)
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b)
    (div_nonneg (rate_nonneg n t U sp) tp.le))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (full_rate hn size sp tp) (by positivity)

theorem rate_dominated {r : ℝ} (hn : w ≤ n) (size : t ≤ U.card)
    (sp : 0 ≤ s) (tp : 0 < θ) (rp : 0 ≤ r) (rs : r ≤ 1)
    (small : 2^w*(s/θ) ≤ r/2) :
    sampleRate n t U s θ ≤ rate n t (univ : Finset (Fin w)) r := by
  have b : t ≤ (univ : Finset (Fin w)).card := size.trans (card_le_univ _)
  have pos : 0 < (multiplicity n t (univ : Finset (Fin w)):ℝ) := Nat.cast_pos.mpr (multiplicity_pos hn b)
  exact le_of_mul_le_mul_right (((full_rate hn size sp tp).trans small).trans
    (rate_lower hn b rp rs)) pos

end
end Designs.Trials
