module

public import OrdinaryDesigns.MaskCondition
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

theorem many_words [Fintype γ]
    (inside : ∀ z, holes mask z ⊆ G) (ep : 0 < ε)
    (size : ((leaves n t ε).card:ℝ) ≤ exp (c*(n:ℝ)^t))
    (cp : 0 < c) (large : 1 ≤ c*(n:ℝ)^t) (l₀ : 1 ≤ c*d₀)
    (ab : 4*c*(n:ℝ)^t ≤ σ^2*Fintype.card ι)
    (good : Fintype.card (ι → γ) ≤
      2*(univ.filter fun z => Supported (G \ holes mask z) F X ε).card) :
    Rich mask G F σ d₀ X := by
  let W := univ.filter fun z => Supported (G \ holes mask z) F X ε
  obtain ⟨G',sub,L,real,le⟩ := group_leaves (X := X) (F := F) ep inside W
    (fun _ m => (mem_filter.mp m).2)
  refine ⟨G',sub,L,real,?_⟩
  let x : ℝ := (leaves n t ε).card
  have xp : 0 < x := Nat.cast_pos.mpr (card_pos.mpr (leaves_ne n t ep))
  have u : 2*x*((2:ℝ)^(n^t/d₀)*exp (-(σ^2*Fintype.card ι))) ≤ 1 := by
    apply group_cost (m := n^t) cp _ l₀ _ _ xp.le <;> simpa using ‹_›
  have v := good.trans (Nat.mul_le_mul_left 2 le)
  rw [Fintype.card_fun,← Nat.mul_assoc] at v
  have bound : (Fintype.card γ:ℝ)^Fintype.card ι ≤ 2*x*(L.card:ℝ) := by
    unfold x
    exact_mod_cast v
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*x)
  apply le_trans _ bound
  calc
    _ = 2*x*((2:ℝ)^(n^t/d₀)*exp (-(σ^2*Fintype.card ι))) *
        (Fintype.card γ:ℝ)^Fintype.card ι := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) u

/-- The sole host input for a common spread sample is fractional
coverage after deleting the prescribed holes for each separate word. -/
theorem rich_sample (ht : t < k) (tp : 1 ≤ t) (cp : 0 < C)
    (sp : 0 < σ) (mp : 0 < μ) :
    ∃ q M d₀ : ℕ, 1 ≤ q ∧ 1 ≤ M ∧ 1 ≤ d₀ ∧
      ∀ᶠ n : ℕ in atTop, ∀ {ι γ : Type} [Fintype ι] [Fintype γ]
        (mask : ι → γ → Family n t) (G : Family n t) (F : Family n k),
        μ*(n:ℝ)^t ≤ Fintype.card ι → (∀ z, holes mask z ⊆ G) →
        (∀ z, ∃ K w, Weights (G \ holes mask z) F K w C) →
        SpreadSupply t q M (Rich mask G F σ d₀) := by
  let c := σ^2*μ/4
  have pos : 0 < c := by unfold c; positivity
  obtain ⟨ε,ep,size⟩ := few_leaves pos
  obtain ⟨q,M,qp,m,draw⟩ := supply ht cp ep
  obtain ⟨d₀,large⟩ := exists_nat_gt (1/c)
  have dpos : 0 < d₀ := Nat.cast_pos.mp (lt_trans (by positivity) large)
  have l₀ := ((div_lt_iff₀' pos).mp large).le
  refine ⟨q,8*M,d₀,qp,by omega,dpos,?_⟩
  filter_upwards [eventually_ge_atTop d₀,draw] with n hn go
  intro ι γ i g mask G F many inside weights
  have h : 1 ≤ c*(n:ℝ)^t := l₀.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hn.trans (Nat.le_self_pow (by omega : t ≠ 0) n)) pos.le)
  have ab : 4*c*(n:ℝ)^t ≤ σ^2 * Fintype.card ι := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left many (sq_nonneg σ)]
  apply (go (fun z => G \ holes mask z) F weights).restrict (dpos.trans_le hn)
  exact fun _ ok => many_words inside ep (size n t) pos h l₀ ab ok

end
end Designs.Masks
