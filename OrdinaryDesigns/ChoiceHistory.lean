module

public import OrdinaryDesigns.LowThresholds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

open Link
variable {active : Site n → Finset (Site n) → Prop}

/-- At each step the state records only the choices already made.
A witness for a run records that state at every direct choice. -/
structure History (active : Site n → Finset (Site n) → Prop)
    (U : Finset (Site n)) (past : Site n → Finset (Site n)) : Prop where
  inc : ∀ S ∈ U, past S ⊆ U
  chain : Nested U past
  live : ∀ S ∈ U, Live (past S) S
  fired : ∀ S ∈ U, active S (past S)
  first : ∀ S ∈ U, ∀ I ⊂ S, ¬active I (past S)

def Stopped (active : Site n → Finset (Site n) → Prop) (U : Finset (Site n)) :=
  ∀ S, Live U S → ¬active S U

theorem History.extend (h : History active U past) (v : Live U S) (a : active S U)
    (p : ∀ I ⊂ S, ¬active I U) :
    History active (insert S U) (Function.update past S U) := by
  have ne : S ∉ U := fun m => v S m (Subset.refl _)
  have fix (I) (i : I ∈ U) : Function.update past S U I = past I :=
    Function.update_of_ne (fun e : I = S => ne (e ▸ i)) _ _
  constructor
  · intro I m
    rcases mem_insert.mp m with rfl|i
    · rw [Function.update_self]; exact subset_insert _ _
    rw [fix _ i]
    exact (h.inc _ i).trans (subset_insert _ _)
  · intro I i J j
    rcases mem_insert.mp i with rfl|u <;> rcases mem_insert.mp j with rfl|l
    · exact Or.inl (Subset.refl _)
    · rw [Function.update_self,fix _ l]
      exact Or.inr (h.inc _ l)
    · rw [Function.update_self,fix _ u]
      exact Or.inl (h.inc _ u)
    rw [fix _ u,fix _ l]
    exact h.chain I u J l
  · intro I m
    rcases mem_insert.mp m with rfl|i
    · rwa [Function.update_self]
    rw [fix _ i]; exact h.live _ i
  · intro I m
    rcases mem_insert.mp m with rfl|i
    · rwa [Function.update_self]
    rw [fix _ i]; exact h.fired _ i
  intro I m
  rcases mem_insert.mp m with rfl|i
  · rwa [Function.update_self]
  rw [fix _ i]; exact h.first _ i

theorem run (active : Site n → Finset (Site n) → Prop) :
    ∃ U past, History active U past ∧ Stopped active U := by
  let R := univ.filter fun U => ∃ past, History active U past
  have empty : History active ∅ (fun _ => ∅) := by
    constructor <;> simp [Nested]
  have ne : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,_,empty⟩⟩
  obtain ⟨U,m,max⟩ := exists_max_image R card ne
  obtain ⟨past,h⟩ := (mem_filter.mp m).2
  refine ⟨U,past,h,?_⟩
  intro S v a
  let Q := univ.filter fun T => Live U T ∧ active T U
  have i : S ∈ Q := mem_filter.mpr ⟨mem_univ _,v,a⟩
  obtain ⟨T,j,min⟩ := exists_min_image Q card ⟨_,i⟩
  obtain ⟨_,l,u⟩ := mem_filter.mp j
  have p (I) (d : I ⊂ T) : ¬active I U := fun y => (card_lt_card d).not_ge
    (min I (mem_filter.mpr ⟨mem_univ _,live_down l (Finset.ssubset_iff_subset_ne.mp d).1,y⟩))
  have b := max (insert T U) (mem_filter.mpr ⟨mem_univ _,_,h.extend l u p⟩)
  rw [card_insert_of_notMem (fun m => l T m (Subset.refl _))] at b
  exact (Nat.lt_succ_self _).not_ge b

end
end Designs.Prune
