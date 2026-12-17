module

public import OrdinaryDesigns.TilePaths
public import OrdinaryDesigns.UniversalWords
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section

variable {n N t k m : ℕ} {h : n ≤ N} {U : Finset (Fin n)} {c : Face n t → ℕ}
  {V W : Family n t}

open Residual Words

abbrev Vertex (k t : ℕ) (U : Finset (Fin n)) :=
  {V : Family n t // Moves k t U ∅ V}

noncomputable instance vertexFintype (k t : ℕ) (U : Finset (Fin n)) :
    Fintype (Vertex k t U) := Fintype.ofFinite _

def edges (k t : ℕ) (U : Finset (Fin n)) : Finset (Vertex k t U × Vertex k t U) :=
  univ.filter fun e => Toggle k U e.1.val e.2.val

theorem Moves.invariant {P : Family n t → Prop}
    (f : ∀ A B, Toggle k U A B → (P A ↔ P B)) (h : Moves k t U V W) : P V ↔ P W := by
  induction h with
  | same => exact Iff.rfl
  | join _ _ a b => exact a.trans b
  | back _ a => exact a.symm
  | change a => exact f _ _ a

theorem graph_connected (k t : ℕ) (U : Finset (Fin n)) : Connected (edges k t U) := by
  intro A ne proper
  by_contra no
  let P := fun V : Family n t => ∃ v ∈ A, v.val = V
  have inv (V W : Family n t) (b : Toggle k U V W) : P V ↔ P W := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      let w : Vertex k t U := ⟨W,.join v.property (.change b)⟩
      by_cases a : w ∈ A
      · exact ⟨w,a,rfl⟩
      exact False.elim (no ⟨(v,w),mem_filter.mpr ⟨mem_univ _,b⟩,Or.inl ⟨hv,a⟩⟩)
    rintro ⟨w,hw,rfl⟩
    let v : Vertex k t U := ⟨V,.join w.property (.back (.change b))⟩
    by_cases a : v ∈ A
    · exact ⟨v,a,rfl⟩
    exact False.elim (no ⟨(v,w),mem_filter.mpr ⟨mem_univ _,b⟩,Or.inr ⟨hw,a⟩⟩)
  obtain ⟨v,hv⟩ := ne
  have all : P ∅ := (v.property.invariant inv).mpr ⟨v,hv,rfl⟩
  apply proper
  apply eq_univ_of_forall
  intro w
  obtain ⟨z,hz,eq⟩ := (w.property.invariant inv).mp all
  exact (show z = w from Subtype.ext eq) ▸ hz

def mask (v : Vertex k t U) := univ \ v.val

theorem vertices_distinct : Function.Injective (mask (U := U) (k := k) (t := t)) := by
  intro a b eq
  apply Subtype.ext
  ext e
  have h := congrArg (fun M : Family n t => e ∈ M) eq
  apply not_iff_not.mp
  simpa [mask] using h

theorem state_vertex (a : AllStates k t U) (s : W ⊆ tile t U) (d : Divisible k (loadOf W)) :
    ∃ v : Vertex k t U, mask v = univ \ W :=
  ⟨⟨W,a W s d⟩,rfl⟩

theorem vertices_many (a : AllStates k t U) (h : Admissible U.card k t 1)
    (size : t ≤ U.card) : 2 ≤ Fintype.card (Vertex k t U) := by
  have p : 0 < (tile t U).card := by rw [tile_size]; exact Nat.choose_pos size
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  refine ⟨⟨⟨∅,.same _⟩,⟨tile t U,a _ (Subset.refl _) (tile_div h)⟩,?_⟩⟩
  intro eq
  exact (card_pos.mp p).ne_empty (congrArg Subtype.val eq.symm)

theorem witness {e : Vertex k t U × Vertex k t U} (a : e ∈ edges k t U) :
    ∃ B : Face n k, (B.val ∩ U).card ≤ t ∧
      Disjoint (mask e.2) (covered t {B}) ∧ mask e.1 = mask e.2 ∪ covered t {B} := by
  obtain ⟨B,h,dj,eq⟩ := (mem_filter.mp a).2
  refine ⟨B,h,?_,?_⟩
  · rw [mask,eq]
    exact sdiff_disjoint.mono_right subset_union_right
  rw [mask,mask,eq]
  ext f
  by_cases hf : f ∈ covered t {B}
  · simp [hf,disjoint_right.mp dj hf]
  simp [hf]

/-- Appendix D, the finite graph of prescriptions. The domain of the masks
may be taken to be all rows of the enlarged set. -/
theorem cap (hk : t ≤ k) (size : k ≤ m) (adm : Admissible m k t 1) :
    ∃ N, ∃ H : Finset (Fin N), H.card = m ∧ AllStates k t H ∧
      Connected (edges k t H) ∧ 2 ≤ Fintype.card (Vertex k t H) := by
  let z := m+(k+t)
  obtain ⟨H,_,eq⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin z)).card by simp [z])
  have room : k+t ≤ ((univ : Finset (Fin z)) \ H).card := by
    rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
    unfold z
    omega
  obtain ⟨N,h,a⟩ := all_states hk room
  have b : (H.map (Fin.castLEEmb h)).card = m := by rw [card_map,eq]
  exact ⟨N,_,b,a,graph_connected _ _ _,vertices_many a (by rwa [b]) (by omega)⟩

end
end Designs.Signed
