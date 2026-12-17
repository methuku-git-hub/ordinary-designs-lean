module

public import OrdinaryDesigns.TableSpread
public import OrdinaryDesigns.Absorb
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}


def point (e : Face n 1) := (card_eq_one.mp e.property).choose

theorem singleton (e : Face n 1) : e.val = {point e} := (card_eq_one.mp e.property).choose_spec

theorem point_inj : Function.Injective (point (n := n)) := by
  intro e f h
  apply Subtype.ext
  rw [singleton e,singleton f,h]

abbrev Grid (W : Family n 1) (r d : ℕ) := (Fin (d+1) × Fin r) ≃ ↥W

def coord (e : Block r d) : Fin (d+1) → Fin r := Fin.cons e.1 e.2

theorem coord_zero (e : Block r d) : coord e 0 = e.1 := by simp [coord]
theorem coord_succ (e : Block r d) (j : Fin d) : coord e j.succ = e.2 j := by simp [coord]

theorem meet_iff (e f : Block r d) : meet e f ↔ ∃ i, coord e i = coord f i := by
  constructor
  · rintro (a|⟨j,a⟩)
    · exact ⟨0,by rw [coord_zero,coord_zero,a]⟩
    exact ⟨j.succ,by rw [coord_succ,coord_succ,a]⟩
  rintro ⟨i,h⟩
  cases i using Fin.cases with
  | zero => exact Or.inl (by simpa [coord_zero] using h)
  | succ j => exact Or.inr ⟨j,by simpa [coord_succ] using h⟩

def row (p : Grid W r d) (e : Block r d) (j : Fin (d+1)) := (p (j,coord e j)).val

theorem row_eq {p : Grid W r d} {e f : Block r d} {i j : Fin (d+1)}
    (h : row p e i = row p f j) : i = j ∧ coord e i = coord f j :=
  Prod.mk.inj (p.injective (Subtype.ext h))

def encode (p : Grid W r d) (e : Block r d) : Face n (d+1) :=
  ⟨univ.image (fun j => point (row p e j)),by
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact fun _ _ h => (row_eq (point_inj h)).1⟩

theorem incident {p : Grid W r d} {e : Block r d} {x : Face n 1} :
    x.val ⊆ (encode p e).val ↔ ∃ j, row p e j = x := by
  rw [singleton x,singleton_subset_iff]
  simp [encode,point_inj.eq_iff]

theorem encode_inj (p : Grid W r d) : Function.Injective (encode p) := by
  intro e f eq
  have same (j : Fin (d+1)) : coord e j = coord f j := by
    have h : (row p e j).val ⊆ (encode p f).val := eq ▸ incident.mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := incident.mp h
    obtain ⟨rfl,a⟩ := row_eq hi
    exact a.symm
  apply Prod.ext
  · simpa [coord_zero] using same 0
  funext j
  simpa [coord_succ] using same j.succ

variable {F : Family n (d+1)}

def bans (p : Grid W r d) (F : Family n (d+1)) :=
  univ.filter fun e => encode p e ∈ F

theorem sparse_bans (p : Grid W r d) (h : 4*((d+1)*delta 1 F) ≤ r^d) :
    Sparse (bans p F) := by
  intro e
  let star := fun i => F.filter fun B => (row p e i).val ⊆ B.val
  have le : ((bans p F).filter (meet e)).card ≤ (univ.biUnion star).card := by
    apply card_le_card_of_injOn (encode p) _ (fun _ _ _ _ eq => encode_inj p eq)
    intro f hf
    obtain ⟨a,b⟩ := mem_filter.mp hf
    obtain ⟨i,eq⟩ := (meet_iff _ _).mp b
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨(mem_filter.mp a).2,incident.mpr ⟨i,by unfold row; rw [eq]⟩⟩⟩
  have each (i : Fin (d+1)) (_ : i ∈ univ) : (star i).card ≤ delta 1 F :=
    degree_le_delta F (row p e i)
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply le.trans (card_biUnion_le.trans (sum_le_sum each |>.trans_eq ?_))
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

end
end Designs.Transversal
