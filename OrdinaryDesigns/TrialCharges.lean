module

public import OrdinaryDesigns.LowerCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {I H Y Z : Site n} {B D : Finset (Site n)}
  {R : α → Site n → ℝ} {w : ℕ} {W : Finset (Fin w)}

open Signed

def tilesAt (W : Finset (Fin w)) (f : Fin w ↪ Fin n) (Y : Site n) :=
  bit (Y ⊆ points W f)

def rowsAt (t : ℕ) (W : Finset (Fin w)) (f : Fin w ↪ Fin n) (Y : Site n) : ℝ :=
  degree (tile t (points W f)) Y

theorem tiles_sum (W : Finset (Fin w)) (Y : Site n) :
    ∑ f : Fin w ↪ Fin n, tilesAt W f Y = multiplicity n Y.card W := by
  rw [multiplicity_eq W (Y := Y) rfl,containing,sites,card_filter]
  push_cast
  apply sum_congr rfl
  intro f _
  by_cases m : Y ⊆ points W f <;> simp [tilesAt,m]

theorem rows_count (t : ℕ) (W : Finset (Fin w)) (f : Fin w ↪ Fin n) (Y : Site n) :
    rowsAt t W f Y = ∑ e ∈ (univ : Family n t).filter (fun e => Y ⊆ e.val),
      tilesAt W f e.val := by
  have eq : (tile t (points W f)).filter (fun e => Y ⊆ e.val) =
      ((univ : Family n t).filter fun e => Y ⊆ e.val).filter
        (fun e => e.val ⊆ points W f) := by
    ext e
    simp only [mem_filter,tile]
    tauto
  rw [rowsAt,degree,eq,card_filter]
  push_cast
  apply sum_congr rfl
  intro e _
  by_cases m : e.val ⊆ points W f <;> simp [tilesAt,m]

theorem rows_sum (t : ℕ) (W : Finset (Fin w)) (Y : Site n) :
    ∑ f : Fin w ↪ Fin n, rowsAt t W f Y = degree (univ : Family n t) Y *
      (multiplicity n t W : ℝ) := by
  simp only [rows_count]
  rw [sum_comm]
  have eq (e : Face n t) : e.val.card = t := e.property
  simp only [tiles_sum,eq,sum_const,nsmul_eq_mul,degree]

theorem tiles_le_rows (tW : t ≤ W.card) (sm : Y.card ≤ t) (f : Fin w ↪ Fin n) :
    tilesAt W f Y ≤ rowsAt t W f Y := by
  unfold tilesAt rowsAt
  by_cases m : Y ⊆ points W f
  · rw [bit_yes m]
    have sz : (points W f).card = W.card := card_map _
    obtain ⟨H,i,v,q⟩ := exists_subsuperset_card_eq m sm (tW.trans_eq sz.symm)
    have pos : 0 < degree (tile t (points W f)) Y :=
      card_pos.mpr ⟨⟨H,q⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,i⟩⟩
    exact_mod_cast pos
  rw [bit_no m]
  positivity

theorem rows_bound (t : ℕ) (W : Finset (Fin w)) (f : Fin w ↪ Fin n) (Y : Site n) :
    rowsAt t W f Y ≤ 2^w * tilesAt W f Y := by
  by_cases m : Y ⊆ points W f
  · rw [tilesAt,bit_yes m,mul_one,rowsAt,degree]
    apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    rw [tile_size,points,card_map]
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (by simpa using card_le_univ W : W.card ≤ w))
  have z : degree (tile t (points W f)) Y = 0 :=
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ h => m
      ((mem_filter.mp h).2.trans (mem_filter.mp (mem_filter.mp h).1).2))
  rw [rowsAt,z,tilesAt,bit_no m,mul_zero,Nat.cast_zero]

end
end Designs.Cut
