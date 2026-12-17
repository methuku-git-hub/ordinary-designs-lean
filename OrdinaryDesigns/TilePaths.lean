module

public import OrdinaryDesigns.PhysicalWalk
public import OrdinaryDesigns.ReserveData
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset Pad
open scoped Classical
noncomputable section

variable {n N t k m : ℕ} {h : n ≤ N} {U : Finset (Fin n)} {c : Face n t → ℕ}
  {V W : Family n t}

open Residual Link

def tile (t : ℕ) (U : Finset (Fin n)) : Family n t :=
  univ.filter fun e => e.val ⊆ U

theorem tile_map (h : n ≤ N) (t : ℕ) (U : Finset (Fin n)) :
    tile t (U.map (Fin.castLEEmb h)) = (tile t U).map (up h t) := by
  ext e
  have inc : U.map (Fin.castLEEmb h) ⊆ old h := map_subset_map.mpr (subset_univ _)
  constructor
  · intro a
    have sub := (mem_filter.mp a).2
    obtain ⟨v,rfl⟩ := (old_face h).mp (sub.trans inc)
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,map_subset_map.mp sub⟩,rfl⟩
  intro a
  obtain ⟨v,hv,rfl⟩ := mem_map.mp a
  exact mem_filter.mpr ⟨mem_univ _,map_subset_map.mpr (mem_filter.mp hv).2⟩

theorem mapped_div (h : n ≤ N) :
    Divisible k (loadOf (W.map (up h t))) ↔ Divisible k (loadOf W) := by
  rw [dvd_iff,dvd_iff]
  constructor
  · intro a j lt u
    rw [← degree_up h]
    exact a j lt _
  intro a j lt u
  by_cases p : u.val ⊆ old h
  · obtain ⟨e,rfl⟩ := (old_face h).mp p
    rw [degree_up]
    exact a _ lt _
  have z : ((W.map (up h t)).filter fun v => u.val ⊆ v.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨m,inc⟩ := mem_filter.mp hv
    obtain ⟨v,_,rfl⟩ := mem_map.mp m
    exact p (inc.trans (up_old h v))
  rw [degree,z,card_empty]
  exact dvd_zero _

def AllStates (k t : ℕ) (U : Finset (Fin n)) :=
  ∀ W ⊆ tile t U, Divisible k (loadOf W) → Moves k t U ∅ W

theorem all_states (hk : t ≤ k) (room : k+t ≤ ((univ : Finset (Fin n)) \ U).card) :
    ∃ N, ∃ h : n ≤ N, AllStates k t (U.map (Fin.castLEEmb h)) := by
  obtain ⟨m,b⟩ := walks hk room
  obtain ⟨N,h,⟨s⟩⟩ := allocate n k t m
  refine ⟨N,h,?_⟩
  intro W sub div
  rw [tile_map] at sub
  obtain ⟨V,a,eq⟩ := subset_map_iff.mp sub
  subst W
  apply s.realise hk
  exact b V (mem_filter.mpr ⟨mem_univ _,fun e he => (mem_filter.mp (a he)).2,
    (mapped_div h).mp div⟩)

theorem tile_degree {u : Face n m} (a : u.val ⊆ U) (le : m ≤ t) :
    degree (tile t U) u.val = (U.card-m).choose (t-m) := by
  rw [degree,tile,filter_filter]
  simp_rw [and_comm]
  exact interval_card u _ le a

theorem tile_div (h : Admissible U.card k t 1) : Divisible k (loadOf (tile t U)) := by
  rw [dvd_iff]
  intro j lt u
  by_cases a : u.val ⊆ U
  · rw [tile_degree a lt.le]
    simpa using h j lt
  have z : ((tile t U).filter fun e => u.val ⊆ e.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    exact a ((mem_filter.mp h).2.trans (mem_filter.mp (mem_filter.mp h).1).2)
  rw [degree,z,card_empty]
  exact dvd_zero _

theorem tile_size (t : ℕ) (U : Finset (Fin n)) :
    (tile t U).card = U.card.choose t := by
  simpa [degree] using
    (tile_degree (u := (⟨∅,card_empty⟩ : Face n 0)) (empty_subset U) (Nat.zero_le t))

end
end Designs.Signed
