module

public import OrdinaryDesigns.TotalCost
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

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

open Link Reserve

open Trials Signed
variable {m d : ℕ} {R : Finset (Fin m)} {X Y : Finset (Fin m ↪ Fin n)}
  {f g : Fin m ↪ Fin n}

def destroyed (t : ℕ) (R : Finset (Fin m)) (Y : Finset (Fin m ↪ Fin n)) (S : Site n) :=
  sample t (points R) (sites Y (points R) S)

def kill (G : Family n t) (R : Finset (Fin m)) (Y : Finset (Fin m ↪ Fin n)) (S : Site n) :=
  (starRows G S ∪ destroyed t R Y S) ∪ layer t {S}

def survivors (R : Finset (Fin m)) (Y : Finset (Fin m ↪ Fin n)) (U : Finset (Site n)) :=
  Y.filter fun f => Live U (points R f)

theorem common_copy (sep : DisjointCopies t Y) (i : f ∈ Y) (j : g ∈ Y)
    (p : e.val ⊆ points R f) (q : e.val ⊆ points R g) : f = g := by
  by_contra ne
  have inc (d : Fin m ↪ Fin n) (s : e.val ⊆ points R d) : e ∈ copies t d :=
    mem_filter.mpr ⟨mem_univ _,s.trans (map_subset_map.mpr (subset_univ _))⟩
  exact disjoint_left.mp (sep _ i _ j ne) (inc _ p) (inc _ q)

theorem protected_row (sep : DisjointCopies t Y) (m : f ∈ Y) (live : Live U (points R f))
    (p : e.val ⊆ points R f) (j : S ∈ U) : e ∉ kill G R Y S := by
  intro h
  apply live _ j
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2.trans p
    obtain ⟨_,g,l,q⟩ := mem_filter.mp h
    obtain ⟨a,s⟩ := mem_filter.mp l
    exact common_copy sep a m q p ▸ s
  rwa [← mem_singleton.mp (mem_filter.mp h).2]

theorem survivors_eq (inc : Y ⊆ X) (sep : DisjointCopies t Y)
    (R : Finset (Fin m)) (U : Finset (Site n)) :
    sample t (points R) (survivors R Y U) =
      sample t (points R) X \ damage (sample t (points R) X \ sample t (points R) Y)
        (kill (sample t (points R) X) R Y) U := by
  ext e
  constructor
  · intro m
    obtain ⟨l,f,i,q⟩ := mem_filter.mp m
    obtain ⟨j,s⟩ := mem_filter.mp i
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,f,inc j,q⟩,?_⟩
    intro b
    rcases mem_union.mp b with h|h
    · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨l,f,j,q⟩)
    obtain ⟨S,i,d⟩ := mem_biUnion.mp h
    exact protected_row sep j s q i d
  intro h
  obtain ⟨i,b⟩ := mem_sdiff.mp h
  have y : e ∈ sample t (points R) Y :=
    by_contra fun a => b (mem_union_left _ (mem_sdiff.mpr ⟨i,a⟩))
  obtain ⟨l,f,m,q⟩ := mem_filter.mp y
  refine mem_filter.mpr ⟨l,f,mem_filter.mpr ⟨m,?_⟩,q⟩
  intro S j r
  apply b
  exact mem_union_right _ (mem_biUnion.mpr ⟨S,j,mem_union_left _ (mem_union_right _
    (mem_filter.mpr ⟨l,f,mem_filter.mpr ⟨m,r⟩,q⟩))⟩)

theorem survives_clean (R : Finset (Fin m)) (Y : Finset (Fin m ↪ Fin n))
    (m : e ∈ sample t (points R) (survivors R Y U)) : Live U e.val := by
  obtain ⟨_,f,i,q⟩ := mem_filter.mp m
  exact live_down (mem_filter.mp i).2 q

end
end Designs.Prune
