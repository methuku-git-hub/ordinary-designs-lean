module

public import OrdinaryDesigns.OfferHost
public import OrdinaryDesigns.ReserveExperiment
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

variable {budget σ ν r ε η μ : ℝ}

open Fourier

/-- Pruning concerns only the marked sample. The tolerance ν is fixed
before the concentration parameter s, which may be arbitrarily small. -/
def Pruning (k t : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ c C₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C₀ ∧
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 → ∀ w : ℕ, ∀ U : Finset (Fin w),
      U.card = h → ∃ ν : ℝ, 0 < ν ∧ ∀ s₀ : ℝ, 0 < s₀ →
      ∃ (s β : ℝ) (J : ℕ), 0 < s ∧ s ≤ s₀ ∧ 0 < β ∧ 1 ≤ J ∧ ∀ᶠ n : ℕ in atTop,
        pr (univ : Finset (Fin w ↪ Fin n)) (rate n t U s)
          (fun Y => ¬Robust (t := t) U (ν*s*n^t) (Estimates k D J h (tick s) β c C₀) Y) ≤ 1/64

/-- Dense colouring at fixed density. The maximum permitted degree of
the mask rows is specified before the lower bound on their number. -/
def Colouring (k t : ℕ) : Prop :=
  ∀ w : ℕ, ∀ U : Finset (Fin w), k ≤ U.card → AllStates k t U →
    ∀ r σ : ℝ, 0 < r → r ≤ 1 → 0 < σ → σ ≤ 1 → ∃ η : ℝ, 0 < η ∧
      ∀ μ : ℝ, 0 < μ → ∃ E q H a b : ℕ, 1 ≤ E ∧ 1 ≤ q ∧ 1 ≤ H ∧ 1 ≤ a ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        ∀ G : Family n t, Dense E G → ∀ F : Family n k, E * delta t F ≤ B n k t →
        ∀ V : Family n t, Uniform V b (tick r) ε →
        ∀ I : Finset (Fin w ↪ Fin n), DisjointCopies t I →
          (∀ i ∈ I, copies t i ⊆ G ∩ V) → μ*n^t ≤ I.card →
          (delta (t-1) (sample t (points univ) I) : ℝ) ≤ η*n →
          SpreadSupply t q H (Rich
            (placedMask (fun i : ↥I => i.val) k t U) (G ∩ V) F σ a)

theorem weaken_uniform {c : ℕ} (le : b ≤ c) (ep : ε ≤ δ)
    (v : Uniform G c r ε) : Uniform G b r δ := by
  intro S hs Y a
  obtain ⟨l,u⟩ := v S (hs.trans le) Y a
  constructor
  · apply le_trans _ l
    exact mul_le_mul_of_nonneg_right (by linarith only [ep]) (Nat.cast_nonneg _)
  apply u.trans
  exact mul_le_mul_of_nonneg_right (by linarith only [ep]) (Nat.cast_nonneg _)

theorem keep_host {V : Family n t} (v : sample t (points univ) X ⊆ V)
    (i) (m : i ∈ keep G F X) : copies t i ⊆ G ∩ V := by
  apply subset_inter (keep_inside ⟨i,m⟩)
  intro e h
  exact v (mem_filter.mpr ⟨mem_univ _,i,keep_sub m,(mem_filter.mp h).2⟩)

theorem sample_mono (sub : I ⊆ X) (t : ℕ) :
    sample t (points univ) I ⊆ sample t (points univ) X := by
  intro e h
  obtain ⟨i,m,b⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,i,sub m,b⟩

theorem delta_mono {V : Family n t} (sub : G ⊆ V) :
    delta (t-1) G ≤ delta (t-1) V :=
  Finset.sup_le fun e _ => (degree_mono sub e.val).trans (degree_le_delta _ _)

theorem host_budget {V : Family n t} (ht : 1 ≤ t) (le : t ≤ b)
    (ep : 0 < ε) (rp : 0 < r) (small : D*(r+2*ε) ≤ 1)
    (v : Uniform V b (tick r) ε) (G : Family n t) : D * delta (t-1) (G ∩ V) ≤ n := by
  have z := uniform_delta ht rp ep (weaken_uniform le le_rfl v)
  have g := (Nat.cast_le.mpr (delta_mono (inter_subset_right (s₁ := G)))).trans z
  have bound := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg D : (0:ℝ) ≤ _)).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) small :
      (D:ℝ)*((r+2*ε)*n) ≤ n)
  exact_mod_cast bound

end
end Designs.Trials
