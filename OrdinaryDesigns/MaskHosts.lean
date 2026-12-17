module

public import OrdinaryDesigns.MaskHostData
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

variable {H : Family n (k+t)} {ξ : ℝ} {Y : Face n (k+t)}

open Pattern Residual
variable {V Z : Family n t} {R : Finset (Finset (Fin n))} {D E : ℕ}

theorem weighted_hosts (ht : t < k) (tp : 1 ≤ t) : WeightedHosts k t := by
  intro a ap al
  obtain ⟨c,ξ,δ,D,cp,xp,dp,d,small,xl,cl,budget⟩ := parameters k t ap
  obtain ⟨ε,ep,cnt⟩ := all_patterns (k+t) t ap al dp
  have pp := base_pos k t ap
  have dpos : 0 < D := by omega
  exact ⟨2/baseRate k t a,1/(2*(D:ℝ)),2*D^(k-t+1),ε,by positivity,by positivity,
    Nat.mul_pos (by decide) (Nat.pow_pos dpos),ep,by
    filter_upwards [cnt,eventually_ge_atTop (2*(k+t))] with n reg hn
    intro G g F f V v Z z
    obtain ⟨dense,sparse⟩ := host_degree d g f tp z
    obtain ⟨H,h⟩ := make_templates ht hn d dense sparse (reg V v) ap al dp budget xp cp xl cl
    rw [show (G ∩ V) \ Z = (G \ Z) ∩ V by ext; simp [and_right_comm]]
    exact ⟨_,_,h.weights small⟩⟩

/-- The dense input to the independent trials, before any lists are exposed. -/
theorem colouring_law (ht : t < k) (tp : 1 ≤ t) : Trials.Colouring k t :=
  colouring ht tp (weighted_hosts ht tp)

/-- The higher strength reserve of §9.2, including all list parameters. -/
theorem reserves : Link.Reserves :=
  Trials.reserves_of_inputs (fun _ _ hk ht => Testing.pruning_law hk.le (by omega))
    (fun _ _ hk ht => colouring_law hk (by omega))

end
end Designs.Masks
