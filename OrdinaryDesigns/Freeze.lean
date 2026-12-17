module

public import OrdinaryDesigns.MarkedWords
public import OrdinaryDesigns.TileAssembly
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Words
open Finset Residual Reserve
open scoped Classical
noncomputable section

variable {n k t : ℕ} {G V : Family n t} {F X D R : Family n k}
  {α ι : Type} [Fintype ι] {L : Finset (ι → α)}
  {mask : ι → α → Family n t}

def holes (mask : ι → α → Family n t) (w : ι → α) := univ.biUnion fun i => mask i (w i)

/-- The first colour of a realisation, with its common residual cells
already excluded from G. Every designated omission is available. -/
def Realises (mask : ι → α → Family n t) (G : Family n t) (F D : Family n k)
    (L : Finset (ι → α)) :=
  ∀ w ∈ L, holes mask w ⊆ G ∧ Fill (loadOf (G \ holes mask w)) F D

theorem drop_missing (a : V ⊆ G) (dj : Disjoint R F)
    (eq : ∀ e, degree R e.val = loadOf (G \ V) e) (X : Family n k) :
    V ⊆ G \ covered t (R \ X) ∧
      Fill (loadOf ((G \ covered t (R \ X)) \ V)) F X := by
  have pair (e : Face n t) :
      degree (R \ X) e.val + degree (R ∩ X) e.val = loadOf (G \ V) e := by
    have dis : Disjoint (R \ X) (R ∩ X) := sdiff_disjoint.mono_right inter_subset_right
    rw [← degree_union dis,sdiff_union_inter,eq]
  constructor
  · intro e h
    refine mem_sdiff.mpr ⟨a h,fun bad => ?_⟩
    have c := pair e
    simp [loadOf,h] at c
    exact (mem_filter.mp bad).2.ne' c.1
  refine ⟨R ∩ X,dj.mono_left inter_subset_left,inter_subset_right,?_⟩
  intro e
  have b := pair e
  by_cases p : 0 < degree (R \ X) e.val
  · have h : e ∈ covered t (R \ X) := mem_filter.mpr ⟨mem_univ _,p⟩
    simp [loadOf,h]
    unfold loadOf at b
    split at b <;> omega
  have h : e ∉ covered t (R \ X) := fun a => p (mem_filter.mp a).2
  simpa [loadOf,h,Nat.eq_zero_of_not_pos p] using b

/-- Freeze just the missing first-colour blocks. This loses a factor at
most two per missing block regardless of the number of colours. -/
theorem freeze (h : Realises mask G F D L) (X : Family n k) :
    ∃ W ⊆ L, ∃ G' ⊆ G, Realises mask G' F X W ∧ L.card ≤ 2^(D \ X).card * W.card := by
  have chooseR (w : ι → α) :
      ∃ R : Family n k, w ∈ L → Disjoint R F ∧ R ⊆ D ∧
        ∀ e, degree R e.val = loadOf (G \ holes mask w) e := by
    by_cases hw : w ∈ L
    · obtain ⟨R,dj,inc,eq⟩ := (h _ hw).2
      exact ⟨R,fun _ => ⟨dj,inc,eq⟩⟩
    exact ⟨∅,fun a => False.elim (hw a)⟩
  choose f use using chooseR
  let key (w : ι → α) := f w \ X
  let W (B : Family n k) := L.filter fun w => key w = B
  have inRange : ∀ w ∈ L, key w ∈ (D \ X).powerset := by
    intro w hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (use w hw).2.1 (Subset.refl _))
  obtain ⟨B,_,largest⟩ := exists_max_image (D \ X).powerset (fun B => (W B).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨W B,filter_subset _ _,G \ covered t B,sdiff_subset,?_,?_⟩
  · intro w hw
    obtain ⟨a,eq⟩ := mem_filter.mp hw
    rw [← eq]
    exact drop_missing (h w a).1 (use _ a).1 (use _ a).2.2 X
  rw [card_eq_sum_card_fiberwise inRange]
  apply (sum_le_sum largest).trans_eq
  rw [sum_const,Nat.nsmul_eq_mul,card_powerset]

end
end Designs.Words
