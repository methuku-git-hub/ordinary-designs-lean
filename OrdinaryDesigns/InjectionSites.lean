module

public import OrdinaryDesigns.AllRoots
public import OrdinaryDesigns.TilePaths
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

def points (D : Finset (Fin w)) (f : Fin w ↪ Fin n) := D.map f

def containing (D : Finset (Fin w)) (Y : Finset (Fin n)) :=
  sites univ (points D) Y

theorem move (eq : Y.card = Z.card) :
    ∃ e : Equiv.Perm (Fin n), Y.map e.toEmbedding = Z := by
  let u := Fintype.equivOfCardEq (α := {x // x ∈ Y}) (β := {x // x ∈ Z}) (by simpa using eq)
  let v := Fintype.equivOfCardEq (α := {x // x ∉ Y}) (β := {x // x ∉ Z})
    (by simp [Fintype.card_subtype_compl,eq])
  let e := (Equiv.sumCompl (fun x => x ∈ Y)).symm.trans
    ((Equiv.sumCongr u v).trans (Equiv.sumCompl (fun x => x ∈ Z)))
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_map,eq])⟩
  intro x m
  obtain ⟨y,h,rfl⟩ := mem_map.mp m
  change e y ∈ Z
  simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos h]
  exact (u ⟨y,h⟩).property

theorem containing_congr (D : Finset (Fin w)) (eq : Y.card = Z.card) :
    (containing D Y).card = (containing D Z).card := by
  obtain ⟨e,rfl⟩ := move eq
  apply card_bij (fun f _ => f.trans e.toEmbedding)
  · intro f m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [points,← Finset.map_map]
    exact map_subset_map.mpr (mem_filter.mp m).2
  · intro f _ g _ h
    apply Function.Embedding.ext
    intro x
    exact e.injective (congrArg (fun z : Fin w ↪ Fin n => z x) h)
  intro g m
  let f := g.trans e.symm.toEmbedding
  have h : f.trans e.toEmbedding = g := by ext x; simp [f]
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩
  have b := (mem_filter.mp m).2
  change Y.map e.toEmbedding ⊆ points D g at b
  rw [← h,points,← Finset.map_map] at b
  exact map_subset_map.mp b

theorem incidence (D : Finset (Fin w)) (Y : Finset (Fin n)) :
    n.choose Y.card * (containing D Y).card = n.descFactorial w * D.card.choose Y.card := by
  let t := Y.card
  have eq : n.choose t * (containing D Y).card =
      ∑ e : Face n t, ∑ f : Fin w ↪ Fin n, if e.val ⊆ points D f then 1 else 0 := by
    have same (e : Face n t) : (containing D e.val).card = (containing D Y).card :=
      containing_congr _ e.property
    simp only [← card_filter]
    change _ = ∑ e : Face n t, (containing D e.val).card
    rw [sum_congr rfl (fun i _ => same i),sum_const,Nat.nsmul_eq_mul,card_univ,face_count,N]
  rw [eq,sum_comm]
  have count (f : Fin w ↪ Fin n) :
      (∑ e : Face n t, if e.val ⊆ points D f then 1 else 0) = D.card.choose t := by
    rw [← card_filter]
    exact (Signed.tile_size _ _).trans (by rw [points,card_map])
  rw [sum_congr rfl (fun i _ => count i),sum_const,Nat.nsmul_eq_mul,card_univ,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

end
end Designs.Pattern
