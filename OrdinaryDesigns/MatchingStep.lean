module

public import OrdinaryDesigns.RoundThreshold
public import OrdinaryDesigns.FiniteReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Round
open Finset Repair Real
open scoped Classical
noncomputable section

variable {n k t C : ℕ} {ι : Type} {E A : Finset ι} {u : ι → Face n k}
    {G W : Family n t} {F X : Family n k} {v f : Face n t} {i j : ι}
    {D ε θ δ p : ℝ}

theorem duration {B a : ℝ} (h : Plan C B θ δ a) {T : ℝ} (pT : 0 ≤ T) :
    ∃ r : ℕ, T ≤ (r:ℝ)*reward B θ ∧ θ*r ≤ 4*B*T + 1 := by
  let m := 4*B*T/θ
  have bp : 0 < B := by linarith [h.width]
  have pt := h.step
  have pos : 0 ≤ m := by unfold m; positivity
  have up := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one pos).le pt.le
  have down := (div_le_iff₀ pt).mp (show 4*B*T/θ ≤ (⌈m⌉₊:ℝ) from Nat.le_ceil _)
  have cut : θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h.width pt.le
    linarith [h.width_step]
  refine ⟨⌈m⌉₊,?_,?_⟩
  · rw [reward,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [down]
  unfold m at up
  rw [mul_add,mul_div_cancel₀ _ pt.ne',mul_one] at up
  exact up.trans (add_le_add le_rfl cut)

/-- A joint survival law at any prescribed reciprocal probability on a
fixed labelled hypergraph. All randomness from the sparse input is past. -/
theorem matching (ht : t ≤ k) : MatchLaw k t := by
  intro C Y hy
  let B := (b k t:ℝ)
  let T := log Y
  let Z := exp (24*B^2*(4*B*T+1))
  have pZ : 0 < Z := exp_pos _
  let δ := (1:ℝ)/(4*Z)
  have dp : 0 < δ := by unfold δ; positivity
  have width : 1 ≤ B := by
    unfold B
    rw [← Nat.cast_one (R := ℝ), Nat.cast_le]
    exact Nat.choose_pos ht
  obtain ⟨θ,a,h⟩ := plan C width dp
  obtain ⟨D₀,works⟩ := h.threshold
  obtain ⟨r,low,high⟩ := duration h (show 0 ≤ T from log_natCast_nonneg _)
  have slack : (δ+δ)*exp (24*B^2*θ*r) ≤ 1/2 := by
    have step : exp (24*B^2*θ*r) ≤ Z := by
      rw [mul_assoc (24*B^2)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left high (by positivity))
    apply (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq
    unfold δ; field_simp; ring
  refine ⟨δ,D₀*2^r,dp,?_⟩
  intro n G F X ι E u D large reg
  exact conclude hy low (h.iterate works ht r dp.le slack large reg)

end
end Designs.Round

public section
namespace Designs

/-- Paper I, §8 in the form needed for the list decomposition. -/
theorem partial_packing {k t κ M : ℕ} (hk : t < k) (ht : 1 ≤ t)
    (hκ : 1 ≤ κ) (hm : 1 ≤ M) : Residual.Nibble k t κ M :=
  Repair.nibble_of_matching hk ht hκ hm (Round.matching hk.le)

/-- The base case of the list decomposition is unconditional. -/
theorem strength_one {d κ M : ℕ} (hd : 1 ≤ d) (hκ : 1 ≤ κ) (hm : 1 ≤ M) :
    Residual.Solves (d+1) 1 1 κ M :=
  Transversal.base_case hm (Protect.matching_of_nibble
    (partial_packing (by omega) le_rfl (by omega) (by omega)))

/-- The remaining input to this proof of Paper I, Lemma 2 is the reserve
construction with exceptional faces and rows at strength at least two. -/
theorem prescribing_of_reserve
    (reserve : ∀ k t κ M, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ M → Residual.ReserveLinks k t κ M) :
    Prescribing :=
  prescribing_of_matching_and_reserve (fun _ _ hk _ => Round.matching hk.le) reserve

end Designs
