module

public import OrdinaryDesigns.PruneMass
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

/-- K S is the set of rows removed or covered at a lower face S.
The first two fields bound its size and the part containing S. -/
structure LowCosts (U : Finset (Site n)) (K : Site n → Family n t)
    (w : Face n t → ℝ) (v : Site n → ℝ) (a C ξ : ℝ) : Prop where
  size : ∀ S ∈ U, mass w (K S) ≤ C*reference t a S
  heavy : ∀ S ∈ U, reference t a S ≤ C*mass w (starRows (K S) S)
  cross : ∀ T ∈ U, ∀ S : Site n, mass w (starRows (K T) S) ≤ C*v (S ∪ T)
  pairs : Mixing t a C ξ v
  prices : ∀ e, 0 ≤ w e
  values : ∀ I, 0 ≤ v I
  density : 0 < a
  pos : 0 < C
  error : 0 < ξ
  points : 1 ≤ n

/-- D may include all damage from choices of size t, including later
ones. The upper bound on earlier lower choices does not charge D. -/
structure LowRun (U : Finset (Site n)) (past : Site n → Finset (Site n))
    (D : Family n t) (K : Site n → Family n t) (w : Face n t → ℝ)
    (a : ℝ) (τ : ℕ → ℝ) : Prop where
  low : U ⊆ lower n t
  chain : Nested U past
  inc : ∀ S ∈ U, past S ⊆ U
  fresh : ∀ S ∈ U, ∀ T ∈ past S, ¬T ⊆ S
  trigger : ∀ S ∈ U, τ S.card * reference t a S ≤
    mass w (starRows (D ∪ (past S).biUnion K) S)
  priority : ∀ S ∈ U, ∀ I ⊂ S, mass w (starRows ((past S).biUnion K) I) ≤
    τ I.card * reference t a I

def prior (U : Finset (Site n)) (past : Site n → Finset (Site n)) (I : Site n) :=
  U.filter fun T => I ⊆ T ∧ ∃ S ∈ U, I ⊂ S ∧ T ∈ past S

def above (U : Finset (Site n)) (I : Site n) := U.filter fun S => I ⊆ S

theorem prior_sub : prior U past I ⊆ above U I := by
  intro T m
  obtain ⟨i,h,_⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,h⟩

theorem star_incl (h : A ⊆ G) (I : Site n) : starRows A I ⊆ starRows G I :=
  fun _ m => mem_filter.mpr ⟨h (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem prior_star (S : Site n) (h : ∀ T ∈ prior U past I, T ∈ past S)
    (K : Site n → Family n t) (m : T ∈ prior U past I) :
    starRows (K T) T ⊆ starRows (starRows ((past S).biUnion K) I) T := by
  intro e l
  obtain ⟨i,q⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨T,h T m,i⟩,
    (mem_filter.mp m).2.1.trans q⟩,q⟩

theorem LowRun.last (h : LowRun U past D K w a τ) (ne : (prior U past I).Nonempty) :
    ∃ S ∈ U, I ⊂ S ∧ ∀ T ∈ prior U past I, T ∈ past S := by
  let F := U.filter fun S => I ⊂ S
  obtain ⟨T,m⟩ := ne
  obtain ⟨Y,q,l,_⟩ := (mem_filter.mp m).2.2
  have f : F.Nonempty := ⟨Y,mem_filter.mpr ⟨q,l⟩⟩
  obtain ⟨S,j,top⟩ := h.chain.latest (filter_subset _ _) f
  refine ⟨S,(mem_filter.mp j).1,(mem_filter.mp j).2,?_⟩
  intro T m
  obtain ⟨Y,q,l,e⟩ := (mem_filter.mp m).2.2
  exact top Y (mem_filter.mpr ⟨q,l⟩) e

end
end Designs.Prune
