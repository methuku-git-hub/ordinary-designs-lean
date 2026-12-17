module

public import OrdinaryDesigns.Deletion
public import OrdinaryDesigns.ReserveInputs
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

variable {N b' : ℕ} {δ x y q ν C₀ Λ : ℝ}

/-- The outstanding dense results are stated independently of the
list model, the hitting times and the prescribed packing. -/
theorem prescribing
    (projection : ∀ k t, t < k → 2 ≤ t → Projections k t)
    (colouring : ∀ k t, t < k → 2 ≤ t → Colouring k t) :
    Prescribing :=
  prescribing_of_inputs
    (fun k t ht tp => pruning ht.le (by omega) (projection k t ht tp)) colouring

end
end Designs.Prune
