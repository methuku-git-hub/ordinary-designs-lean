module

public import OrdinaryDesigns.Binomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t h v : ℕ}

/-- Probability of fewer than v successes. -/
def lowerTail (M v : ℕ) (p : ℝ) := ∑ j ∈ range v, bin p M j

def psi (t v : ℕ) (F : Family n k) (p : ℝ) :=
  ∑ e : Face n t, lowerTail (B n k t - degree F e.val) v p

/-- Equation (2.3), with the factorial correction. -/
def AtWindow (n k t v : ℕ) (p x : ℝ) : Prop :=
  p * B n k t = Real.log (N n t) + ((v-1 : ℕ) : ℝ) * Real.log (Real.log (N n t)) -
    Real.log ((v-1).factorial : ℝ) + x

def Approximation (k t h : ℕ) (η : ℝ) (event : {n : ℕ} → ℕ → Family n k → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : Family n k,
    (delta t F : ℝ) ≤ η * B n k t → ∀ v, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    |bernoulli F p (event v) - Real.exp (-psi t v F p)| < ε

def CompleteLimit (k t h : ℕ) : Prop :=
  ∀ x ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v, 1 ≤ v → v ≤ h →
    Admissible n k t v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → AtWindow n k t v p x →
    |bernoulli (∅ : Family n k) p (HasDesign t v) - Real.exp (-Real.exp (-x))| < ε

/-- Paper I, Corollary 3. The error is uniform in the allowed host and p. -/
def Window : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
    Approximation k t h η (fun v => HasDesign t v) ∧ CompleteLimit k t h

/-- The no-deficient-row estimate, independent of existence of designs. -/
def NoDeficiency : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    Approximation k t h (1/4) (fun v => MinDegree t v)

/-- The remaining one-row asymptotic in the complete host. -/
def CriticalMean : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ x ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v, 1 ≤ v → v ≤ h →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → AtWindow n k t v p x →
    |psi t v (∅ : Family n k) p - Real.exp (-x)| < ε

/-- Remove the factor 1/u by choosing u before the large-order cutoff. -/
theorem estimate_of_ordinary (ordinary : OrdinaryAt k t) (hk : k > t) (ht : 1 ≤ t) (hh : 1 ≤ h) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : Family n k, (delta t F : ℝ) ≤ η * B n k t →
      ∀ v, 1 ≤ v → v ≤ h → Admissible n k t v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      |bernoulli F p (HasDesign t v) - bernoulli F p (MinDegree t v)| < ε := by
  obtain ⟨η, pos, _, hit⟩ := ordinary h hk ht hh
  refine ⟨min η (1/4), lt_min pos (div_pos zero_lt_one Nat.ofNat_pos), min_le_right _ _, ?_⟩
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨n₀, _, large⟩ := hit (r+1) (Nat.succ_pos _)
  refine ⟨n₀, ?_⟩
  intro n hn F hf v hv vh adm p hp hp'
  obtain ⟨Z, sub, bnd, good⟩ :=
    large n hn F (hf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have evt : Except (r+1) F (Hits t h) := ⟨Z,sub,bnd,fun w hw hz => (good w hw hz).1⟩
  have le := window_transfer hp hp' hv vh adm evt
  rw [Nat.cast_add, Nat.cast_one, mul_comm] at le
  exact lt_of_le_of_lt ((le_div_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg r)
    zero_lt_one)).mpr le) hr

def WindowAt (k t : ℕ) : Prop :=
  ∀ h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
    Approximation k t h η (fun v => HasDesign t v) ∧ CompleteLimit k t h

theorem window_at (ordinary : OrdinaryAt k t) (rows : NoDeficiency)
    (mean : CriticalMean) : WindowAt k t := by
  intro h hk ht hh
  obtain ⟨η, pos, small, compare⟩ := estimate_of_ordinary ordinary hk ht hh
  have approx : Approximation k t h η (fun v => HasDesign t v) := by
    intro ε hε
    obtain ⟨N₁, a⟩ := compare (ε/2) (half_pos hε)
    obtain ⟨N₂, b⟩ := rows k t h hk ht hh (ε/2) (half_pos hε)
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn F hf v hv vh adm p hp hp'
    have h1 := a n (le_of_max_le_left hn) F hf v hv vh adm p hp hp'
    have h2 := b n (le_of_max_le_right hn) F (hf.trans
      (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))) v hv vh adm p hp hp'
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  refine ⟨η, pos, small, approx, ?_⟩
  intro x ε hε
  obtain ⟨δ, hδ, cont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := -Real.exp (-x))) (ε/2) (half_pos hε)
  obtain ⟨N₁, a⟩ := approx (ε/2) (half_pos hε)
  obtain ⟨N₂, b⟩ := mean k t h hk ht hh x δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn v hv vh adm p hp hp' win
  have hf : (delta t (∅ : Family n k) : ℝ) ≤ η * B n k t := by
    rw [delta_empty, Nat.cast_zero]
    exact mul_nonneg pos.le (Nat.cast_nonneg _)
  have h1 := a n (le_of_max_le_left hn) ∅ hf v hv vh adm p hp hp'
  have h2 := b n (le_of_max_le_right hn) v hv vh p hp hp' win
  have close : dist (-psi t v (∅ : Family n k) p) (-Real.exp (-x)) < δ := by
    rw [dist_neg_neg, Real.dist_eq]
    exact h2
  have h3 := cont close
  rw [Real.dist_eq] at h3
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h3).trans_eq (add_halves ε))

theorem window_of_estimates (ordinary : Ordinary) (rows : NoDeficiency)
    (mean : CriticalMean) : Window :=
  fun k t => window_at (ordinary k t) rows mean

end
end Designs
