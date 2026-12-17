module

public import OrdinaryDesigns.ComponentMass
public import OrdinaryDesigns.IndexedMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

/-- Contraction after charging for all excluded rows. Half of the exponent
is kept for the localisation of the correction terms. -/
def Decays (M : ℕ) [NeZero M] (tiles : Finset (Family n t))
    (A : Family n t) (Q : Family n k) (r c l : ℝ) :=
  ∀ f ∈ (model M tiles A Q).parts, cost Q r f * c^(hood tiles Q (supp f)).card ≤
    exp (-(l*wt f)) * exp (-(l*wt f))

theorem site_bound (hc : 1 ≤ c) (lp : 0 ≤ l) (d : c*δ ≤ c-1)
    (small : RootMass M tiles A Q l δ) (dec : Decays M tiles A Q r c l) :
    SiteBound M tiles A Q r c := by
  intro e
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum ?_) (small e))
    (zero_le_one.trans hc)) d
  intro f h
  apply (dec _ (mem_filter.mp h).1).trans
  have le : exp (-(l*wt f)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_le_mul_of_nonneg_right (le.trans (by norm_num : (1:ℝ) ≤ 2)) (exp_pos _).le

theorem zone_bound (hc : 1 ≤ c) (rp : 0 ≤ r)
    (dec : Decays M tiles A Q r c l) (a : U ∈ clusters M tiles A Q) :
    (2:ℝ)^U.card * (∏ f ∈ U, cost Q r f) * c^((model M tiles A Q).zone U).card ≤
      exp (-(l*wt (total U))) * ∏ f ∈ U, activity l f := by
  have cp := zero_le_one.trans hc
  have z : ((model M tiles A Q).zone U).card ≤ ∑ f ∈ U, (hood tiles Q (supp f)).card :=
    card_biUnion_le
  have price (f : Word n t M) : 0 ≤ cost Q r f := pow_nonneg rp _
  have le := pow_le_pow_right₀ hc z
  rw [← prod_pow_eq_pow_sum] at le
  apply (mul_le_mul_of_nonneg_left le (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => price _))).trans
  rw [mul_assoc,← prod_mul_distrib]
  apply (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun f _ => mul_nonneg (price f) (pow_nonneg cp _))
    (fun f h => dec _ ((Model.mem.mp a).1 h))) (by positivity)).trans
  rw [act_prod _ a,prod_mul_distrib,← exp_sum,sum_neg_distrib,← mul_sum,← Nat.cast_sum,
    ← weight_total a]
  exact le_of_eq (by ring)

theorem correction_bound {ι : Type} {I : Finset ι} (roots : Finset ι → Family n t)
    (bill : ι → ℝ) (small : exp (∑ i ∈ I, exp (-bill i)) < 2)
    (hc : 1 ≤ c) (rp : 0 ≤ r)
    (mass : RootMass M tiles A Q l δ) (dec : Decays M tiles A Q r c l)
    (enc : ∀ U ∈ (model M tiles A Q).corrections (allowed M k tiles A) A,
      ∃ S ⊆ I, S.Nonempty ∧
        (∀ f ∈ U, ¬ Disjoint (supp f) (roots S)) ∧
        (∑ i ∈ S, bill i) + (roots S).card * δ ≤ l * wt (total U)) :
    CorrBound M tiles A Q r c := by
  apply indexed (act_pos _) mass roots (fun _ => (exp_pos _).le) small
  intro U h
  obtain ⟨S,m,ne,hit,b⟩ := enc U h
  have a : U ∈ clusters M tiles A Q := (mem_filter.mp h).1
  refine ⟨S,mem_powerset.mpr m,ne,fun f hf =>
    mem_filter.mpr ⟨(Model.mem.mp a).1 hf,hit f hf⟩,?_⟩
  refine (zone_bound hc rp dec a).trans (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun _ _ => act_pos _ _))
  rw [← exp_sum,← exp_add,exp_le_exp,sum_neg_distrib]
  linarith

end
end Designs.Fourier
