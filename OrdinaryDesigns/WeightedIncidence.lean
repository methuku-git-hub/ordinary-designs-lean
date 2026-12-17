module

public import OrdinaryDesigns.IndependentBits
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}


/-- Number of rows of S touched by a given block. -/
def touches (S : Family n t) (T : Face n k) :=
  (S.filter fun f => f.val ⊆ T.val).card

theorem touches_all (T : Face n k) :
    touches (univ : Family n t) T = b k t := by
  have eq := interval_card (t := t) (⟨∅,rfl⟩ : Face n 0) T.val (Nat.zero_le _) (empty_subset _)
  simpa only [empty_subset,true_and,Nat.sub_zero,T.property,touches,b] using eq

theorem touches_le (S : Family n t) (T : Face n k) : touches S T ≤ b k t :=
  (card_le_card (filter_subset_filter _ (subset_univ S))).trans_eq (touches_all T)

theorem flip (S : Family n t) (w : Face n k → ℝ) :
    (∑ e ∈ S, ∑ T : Face n k with e.val ⊆ T.val, w T) =
      ∑ T, w T * (touches S T : ℝ) := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem touched_sum (law : Balanced G F w) {S : Family n t} (sub : S ⊆ G) :
    ∑ T, w T * (touches S T : ℝ) = (S.card : ℝ) := by
  rw [← flip,sum_congr rfl (fun e he => law.sums e (sub he)),sum_const,nsmul_eq_mul,mul_one]

def pointMean (w : Face n k → ℝ) (h : Face n k → ℝ) (e : Face n t) :=
  ∑ T : Candidate k e, w T.val / 2 * h T.val

theorem point_sum (t : ℕ) (w h : Face n k → ℝ) :
    (∑ e : Face n t, pointMean w h e) = b k t / (2:ℝ) * (∑ T, w T * h T) := by
  have atE (e : Face n t) (_ : e ∈ univ) : pointMean w h e =
      ∑ T : Face n k with e.val ⊆ T.val, w T / 2 * h T :=
    (sum_subtype _ (fun _ => by simp) (fun T : Face n k => w T / 2 * h T)).symm
  rw [sum_congr rfl atE,flip,mul_sum]
  exact sum_congr rfl fun T _ => by rw [touches_all]; ring

theorem mean_touched (law : Balanced G F w) {S : Family n t} (sub : S ⊆ G) :
    (∑ e : Face n t, ∑ _j : Fin m, pointMean w (fun T => touches S T) e) =
      (m : ℝ) * b k t / 2 * S.card := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [point_sum,touched_sum law sub]
  ring

theorem accepted_sum (e : Face n t) (w h : Face n k → ℝ) :
    single w e (fun T v => if v then h T.val else 0) = pointMean w h e := by
  simp [single,pointMean,atom]

end
end Designs.Thin
