module

public import OrdinaryDesigns.Grid

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}


def entry (A : Table r d) (x : Fin r) : Block r d := (x,fun j => A j x)

theorem contains_entry (A : Table r d) (x : Fin r) : Contains A (entry A x) :=
  fun _ => rfl

def matching (p : Grid W r d) (A : Table r d) := univ.image fun x => encode p (entry A x)

theorem mem_matching {p : Grid W r d} {A : Table r d} {e : Block r d} :
    encode p e ∈ matching p A ↔ Contains A e := by
  constructor
  · intro h
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    exact (encode_inj p eq) ▸ contains_entry A x
  intro h
  exact mem_image.mpr ⟨e.1,mem_univ _,congrArg (encode p) (Prod.ext rfl (funext h))⟩

theorem matching_inj (p : Grid W r d) : Function.Injective (matching p) := by
  intro A B eq
  funext j
  apply Equiv.ext
  intro x
  have hx : encode p (entry A x) ∈ matching p B :=
    eq ▸ mem_matching.mpr (contains_entry A x)
  exact ((mem_matching.mp hx) j).symm

theorem packing (p : Grid W r d) (A : Table r d) : IsPacking 1 (matching p A) := by
  apply Finset.sup_le
  intro x _
  apply card_le_one.mpr
  intro B hb D hd
  obtain ⟨m,b⟩ := mem_filter.mp hb
  obtain ⟨m',a⟩ := mem_filter.mp hd
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m'
  obtain ⟨i,hi⟩ := incident.mp b
  obtain ⟨j,hj⟩ := incident.mp a
  obtain ⟨rfl,eq⟩ := row_eq (hi.trans hj.symm)
  have same : entry A u = entry A v := Classical.byContradiction fun ne =>
    separate (contains_entry A u) (contains_entry A v) ne ((meet_iff _ _).mpr ⟨_,eq⟩)
  exact congrArg _ same

theorem covers (p : Grid W r d) (A : Table r d) (x : Face n 1) :
    0 < degree (matching p A) x.val ↔ x ∈ W := by
  rw [degree,card_pos]
  constructor
  · rintro ⟨B,hb⟩
    obtain ⟨m,h⟩ := mem_filter.mp hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    obtain ⟨i,rfl⟩ := incident.mp h
    exact (p _).property
  intro hx
  obtain ⟨⟨i,y⟩,eq⟩ := p.surjective ⟨x,hx⟩
  have atCol : ∃ u : Fin r, coord (entry A u) i = y := by
    cases i using Fin.cases with
    | zero => exact ⟨y,coord_zero _⟩
    | succ j => exact ⟨(A j).symm y,(coord_succ _ j).trans ((A j).apply_symm_apply _)⟩
  obtain ⟨u,hit⟩ := atCol
  exact ⟨_,mem_filter.mpr ⟨mem_matching.mpr (contains_entry A u),
    incident.mpr ⟨i,by rw [row,hit,eq]⟩⟩⟩

theorem degrees (p : Grid W r d) (A : Table r d) (x : Face n 1) :
    degree (matching p A) x.val = Residual.loadOf W x := by
  unfold Residual.loadOf
  split
  · rename_i hx
    exact le_antisymm ((degree_le_delta _ x).trans (packing p A)) ((covers p A x).mpr hx)
  rename_i hx
  exact Nat.eq_zero_of_not_pos (fun a => hx ((covers p A x).mp a))

theorem avoids {p : Grid W r d} {F : Family n (d+1)} {A : Table r d}
    (ok : A ∈ tables (bans p F) ∅) : Disjoint (matching p A) F := by
  apply disjoint_left.mpr
  intro B hb hf
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp ok).2.1 _ (mem_filter.mpr ⟨mem_univ _,hf⟩) (contains_entry _ u)

end
end Designs.Transversal
