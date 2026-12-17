module

public import OrdinaryDesigns.OfferSelection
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

def TypicalOffers (s θ δ : ℝ) (U : Finset (Fin w)) (G : Family n t)
    (F : Family n k) (X : Finset (Fin w ↪ Fin n)) :=
  Typical (unfit w G F) (neighbors t) (expected n t U s θ) δ X

theorem plenty (ht : 1 ≤ t) (size : t ≤ U.card) (tp : 0 < θ) (sp : 0 < s) (ss : s ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 512 ≤ expected n t U s θ := by
  obtain ⟨m,b⟩ := exists_nat_gt ((2*widthCost w:ℝ)*512/(s/θ))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (2*w)] with n large hn
  have c : 0 < (widthCost w:ℝ) := by unfold widthCost; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*widthCost w:ℝ))
  refine le_trans ?_ (expected_lower hn size sp.le ss tp)
  apply (div_le_iff₀' (by positivity : 0 < s/θ)).mp
  exact b.le.trans (by exact_mod_cast large.trans (Nat.le_self_pow (by omega : t ≠ 0) n))

theorem typical_offers (ht : t ≤ k) (sz : k ≤ w) (size : t ≤ U.card) (hn : 2*w ≤ n)
    (tp : 0 < θ) (sp : 0 < s) (low : 2*s ≤ θ)
    (dp : 0 < δ) (ds : 256*δ ≤ 1) (small : 2^w*(2^w*(s/θ)) ≤ δ)
    (ep : 1 ≤ E) (budget : ((t:ℝ)+1)*widthCost w ≤ δ*E)
    (host : Dense E G) (few : E*delta t F ≤ B n k t)
    (big : 512 ≤ expected n t U s θ) :
    pr univ (sampleRate n t U s θ) (fun X => ¬TypicalOffers s θ δ U G F X) ≤ 1/8 := by
  have e : 0 < (E:ℝ) := Nat.cast_pos.mpr ep
  have le : w ≤ n := by omega
  refine typical (div_nonneg (rate_nonneg _ _ _ sp.le) tp.le)
    ((sample_rate_le sp.le tp low le size).trans (tick_le _)) dp ds ?_ ?_ ?_ ?_ ?_ big
  · exact fun i _ => (neighbor_bound le size sp.le tp i).trans small
  · exact fun _ _ => subset_univ _
  · exact fun _ _ => notMem_erase _ _
  · rw [card_univ]
    apply le_of_mul_le_mul_left _ e
    have lim : E*((unfit w G F).card:ℝ) ≤ ((t:ℝ)+1)*widthCost w*Fintype.card (Fin w ↪ Fin n) :=
      by exact_mod_cast unfit_bound ht sz hn host few
    refine lim.trans ((mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)).trans_eq ?_)
    ring
  · rw [card_univ]; rfl

theorem TypicalOffers.bounds (a : TypicalOffers s θ δ U G F X) (hn : 2*w ≤ n)
    (size : t ≤ U.card) (dp : 0 < δ) (sp : 0 < s) (ss : s ≤ 1) (tp : 0 < θ) :
    s/θ*n^t ≤ (8*widthCost w:ℝ)*(keep G F X).card ∧
      (X.card:ℝ) ≤ 32*(s/θ*n^t) ∧ ((X \ keep G F X).card:ℝ) ≤ 64*δ*(s/θ*n^t) := by
  have b := expected_upper (by omega : w ≤ n) size sp.le tp
  refine ⟨(expected_lower hn size sp.le ss tp).trans ?_,
    a.2.1.trans (mul_le_mul_of_nonneg_left b (by norm_num)),
    a.2.2.trans (mul_le_mul_of_nonneg_left b (by positivity))⟩
  have v : expected n t U s θ/4 ≤ ((keep G F X).card : ℝ) := a.1
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (widthCost w) : (0:ℝ) ≤ _)]

end
end Designs.Trials
