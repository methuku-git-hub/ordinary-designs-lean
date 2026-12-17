module

public import OrdinaryDesigns.FiniteCap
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

def place (f : Fin n ↪ Fin N) (k : ℕ) : Face n k ↪ Face N k where
  toFun T := ⟨T.val.map f,by rw [card_map,T.property]⟩
  inj' := fun _ _ eq => Subtype.ext (map_inj.mp (congrArg Subtype.val eq))

theorem placement_div (f : Fin n ↪ Fin N) (a : Divisible k (loadOf (W.map (place f t)))) :
    Divisible k (loadOf W) := by
  rw [Link.dvd_iff] at a ⊢
  intro j lt u
  have h := a j lt (place f j u)
  have eq : degree (W.map (place f t)) (place f j u).val = degree W u.val := by
    rw [degree,degree,filter_map,card_map]
    congr 1
    exact filter_congr fun _ _ => map_subset_map
  rwa [eq] at h

theorem place_tile (f : Fin n ↪ Fin N) (t : ℕ) (U : Finset (Fin n)) :
    tile t (U.map f) = (tile t U).map (place f t) := by
  ext e
  constructor
  · intro he
    obtain ⟨A,inc,eq⟩ := subset_map_iff.mp (mem_filter.mp he).2
    have sz := e.property
    rw [eq,card_map] at sz
    exact mem_map.mpr ⟨⟨A,sz⟩,mem_filter.mpr ⟨mem_univ _,inc⟩,Subtype.ext eq.symm⟩
  intro he
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  exact mem_filter.mpr ⟨mem_univ _,map_subset_map.mpr (mem_filter.mp ha).2⟩

theorem place_trace (f : Fin n ↪ Fin N) (t : ℕ) (B : Face n k) :
    covered t {place f k B} = (covered t {B}).map (place f t) := by
  have a {z : ℕ} (T : Face z k) : covered t {T} = tile t T.val := by
    ext e
    simp [Thin.cover_mem,tile]
  rw [a,a]
  exact place_tile f t B.val

def Roles (aux : Vertex k t U × Vertex k t U → Face n k) :=
  ∀ e ∈ edges k t U, ((aux e).val ∩ U).card ≤ t ∧
    Disjoint (mask e.2) (covered t {aux e}) ∧ mask e.1 = mask e.2 ∪ covered t {aux e}

theorem roles (size : k ≤ U.card) :
    ∃ aux : Vertex k t U × Vertex k t U → Face n k, Roles aux := by
  obtain ⟨A,_,a⟩ := exists_subset_card_eq size
  have each (e : Vertex k t U × Vertex k t U) : ∃ B : Face n k, e ∈ edges k t U →
      (B.val ∩ U).card ≤ t ∧ Disjoint (mask e.2) (covered t {B}) ∧
        mask e.1 = mask e.2 ∪ covered t {B} := by
    by_cases h : e ∈ edges k t U
    · obtain ⟨B,b⟩ := witness h
      exact ⟨B,fun _ => b⟩
    exact ⟨⟨A,a⟩,fun m => False.elim (h m)⟩
  exact Classical.axiomOfChoice each

variable {ι : Type} {aux : Vertex k t U × Vertex k t U → Face n k}
  {F : Family N k} {f : ι → (Fin n ↪ Fin N)}

def placed (f : ι → (Fin n ↪ Fin N)) (t : ℕ) (i : ι) :=
  (univ : Family n t).map (place (f i) t)

def placedMask (f : ι → (Fin n ↪ Fin N)) (k t : ℕ) (U : Finset (Fin n))
    (i : ι) (v : Vertex k t U) := (mask v).map (place (f i) t)

/-- The finite graph roles are chosen before the random placements f. -/
def layout (all : AllStates k t U) (role : Roles aux)
    (apart : ∀ i j, i ≠ j → Disjoint (placed f t i) (placed f t j))
    (clean : ∀ i e, e ∈ edges k t U → place (f i) k (aux e) ∉ F) :
    Layout (edges k t U) F (placedMask f k t U) where
  part := placed f t
  tile i := (tile t U).map (place (f i) t)
  aux i e := place (f i) k (aux e)
  fixedRows i e := placedMask f k t U i e.2
  apart := apart
  sub _ := map_subset_map.mpr (subset_univ _)
  state := by
    intro i W sub div
    obtain ⟨V,a,rfl⟩ := subset_map_iff.mp sub
    obtain ⟨v,eq⟩ := state_vertex all a (placement_div _ div)
    exact ⟨v,by rw [placedMask,eq,map_sdiff]; rfl⟩
  clean := clean
  trace := by
    intro i e _
    rw [place_trace]
    exact map_subset_map.mpr (subset_univ _)
  common := fun _ _ _ => map_subset_map.mpr (subset_univ _)
  split := by
    intro i e he
    rw [place_trace]
    exact (disjoint_map _).mpr (role _ he).2.1
  change := by
    intro i e he a h
    rcases h with rfl | rfl
    · right
      rw [placedMask,(role _ he).2.2,map_union,place_trace]
      rfl
    exact Or.inl rfl

end
end Designs.Signed
