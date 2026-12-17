module

public import OrdinaryDesigns.MaskLeaves
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

open Words Residual Trials Sampling
variable [Fintype ι] {mask : ι → γ → Family n t} {σ μ : ℝ} {M d₀ : ℕ}

theorem Supported.leave (h : Supported (G \ A) F X ε) (inc : A ⊆ G) :
    ∃ Z ∈ leaves n t ε, A ⊆ G \ Z ∧ Fill (loadOf ((G \ Z) \ A)) F X := by
  obtain ⟨P,i,ok,pack,size⟩ := h
  let Z := (G \ A) \ covered t P
  have p : covered t P ⊆ G \ A := by
    intro e m
    obtain ⟨B,b,q⟩ := Thin.cover_mem.mp m
    exact (mem_filter.mp (ok b)).2.2 _ q
  have eq : (G \ Z) \ A = covered t P := by
    ext e
    constructor
    · intro m
      obtain ⟨x,y⟩ := Finset.mem_sdiff.mp m
      by_contra v
      exact (Finset.mem_sdiff.mp x).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x).1,y⟩,v⟩)
    intro m
    obtain ⟨x,y⟩ := Finset.mem_sdiff.mp (p m)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨x,fun z => (Finset.mem_sdiff.mp z).2 m⟩,y⟩
  refine ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),size⟩,
    ?_,?_⟩
  · intro e m
    refine Finset.mem_sdiff.mpr ⟨inc m,?_⟩
    intro z
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp z).1).2 m
  rw [eq]
  refine ⟨P,disjoint_left.mpr (fun B m => (mem_filter.mp (ok m)).2.1),i,?_⟩
  intro e
  have l := (degree_le_delta P e).trans pack
  simp only [loadOf,covered,mem_filter,mem_univ,true_and]
  split <;> omega

theorem group_leaves (ep : 0 < ε) (inside : ∀ z, holes mask z ⊆ G)
    (W : Finset (ι → γ)) (good : ∀ z ∈ W, Supported (G \ holes mask z) F X ε) :
    ∃ G' ⊆ G, ∃ L, Realises mask G' F X L ∧ W.card ≤ (leaves n t ε).card * L.card := by
  let P := fun (z : ι → γ) (Z : Family n t) =>
    holes mask z ⊆ G \ Z ∧ Fill (loadOf ((G \ Z) \ holes mask z)) F X
  have chooseZ (z : ι → γ) : ∃ Z, z ∈ W → Z ∈ leaves n t ε ∧ P z Z := by
    by_cases m : z ∈ W
    · obtain ⟨Z,a,b⟩ := (good z m).leave (inside z)
      exact ⟨Z,fun _ => ⟨a,b⟩⟩
    exact ⟨∅,fun z => False.elim (m z)⟩
  choose f ok using chooseZ
  let B (Z) := W.filter fun z => f z = Z
  obtain ⟨Z,_,best⟩ := exists_max_image _ (fun Z => (B Z).card) (leaves_ne n t ep)
  refine ⟨G \ Z,sdiff_subset,B Z,?_,?_⟩
  · intro z m
    obtain ⟨x,y⟩ := mem_filter.mp m
    rw [← y]
    exact (ok z x).2
  have sub : ∀ z ∈ W, f z ∈ leaves n t ε := fun z m => (ok z m).1
  rw [card_eq_sum_card_fiberwise sub]
  exact (sum_le_sum best).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])

end
end Designs.Masks
