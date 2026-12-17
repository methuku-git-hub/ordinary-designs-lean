module

public import OrdinaryDesigns.Contact
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Repair
open Finset Balance Thin Residual Request
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {A L R κ M r : ℕ} {V W : Family n t} {Q : Family n k} {v : Face n t}

def visits (P : Family n k) (y : Lists n k t r) :=
  score (hit P) y (fun _ _ => true)

theorem hit_le (P : Family n k) (y : Lists n k t r) :
    ((P ∩ seen y).card : ℝ) ≤ visits P y := by
  have whole : sample y (fun _ _ => true) = seen y := by simp [sample,seen]
  apply (hit_score (show P ∩ seen y ⊆ sample y (fun _ _ => true) from
    by rw [whole]; exact inter_subset_right)).trans
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    simp only [ite_true,hit]
    split
    · rename_i h
      rw [ite_eq_left (mem_inter.mp h).1]
    split <;> norm_num

def rowScore (P : Family n k) (v : Face n t) : ℝ :=
  ∑ T : Candidate k v, hit P T.val

theorem total_score (P : Family n k) (t r : ℕ) :
    (∑ e : Face n t, ∑ _ : Fin r, rowScore P e) = (r:ℝ)*b k t*P.card := by
  have row (e : Face n t) : rowScore P e =
      ∑ T : Face n k with e.val ⊆ T.val, hit P T :=
    (sum_subtype _ (fun _ => by simp) (hit P)).symm
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,row]
  rw [Thin.flip]
  simp only [touches_all,← sum_mul]
  have s : ∑ T, hit P T = (P.card:ℝ) := by simp [hit]
  rw [s]; ring

theorem list_atom (ht : t ≤ k) (hn : k ≤ n) (P : Family n k) (v : Face n t) (a : ℝ) :
    ∑ T : Candidate k v, exp (a*hit P T.val) ≤
      (B n k t:ℝ) * exp ((exp a / B n k t)*rowScore P v) := by
  have bp : 0 < (B n k t:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hn _))
  have size := (Fintype.card_congr (Sampling.alphabet ht v)).trans (Fintype.card_fin _)
  have cmp (T : Candidate k v) (_ : T ∈ univ) : exp (a*hit P T.val) ≤ exp a*hit P T.val + 1 := by
    unfold hit
    split <;> simp
  apply (sum_le_sum cmp).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,size,nsmul_eq_mul,mul_one]
  apply (div_le_iff₀' bp).mp
  apply le_trans _ (add_one_le_exp _)
  exact le_of_eq (by unfold rowScore; field_simp)

theorem visits_moment (ht : t ≤ k) (hn : k ≤ n) (P : Family n k) (tlt : ℝ) (r : ℕ) :
    ∑ y : Lists n k t r, exp (tlt * visits P y) ≤
      Fintype.card (Lists n k t r) *
        exp ((exp tlt / B n k t) * (r*b k t*(P.card:ℝ))) := by
  let f (e : Face n t) (_ : Fin r) (T : Candidate k e) := exp (tlt*hit P T.val)
  have size (e : Face n t) : Fintype.card (Candidate k e) = B n k t :=
    (Fintype.card_congr (Sampling.alphabet ht e)).trans (Fintype.card_fin _)
  have eq : (Fintype.card (Lists n k t r):ℝ) =
      ∏ _ : Face n t, ∏ _ : Fin r, (B n k t:ℝ) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_fin,size,Nat.cast_pow,
      prod_const,card_univ]
  rw [eq,← total_score P t r]
  simp only [visits,score,ite_true,mul_sum,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e (u : Fin r → Candidate k e) => ∏ j, f e j (u j))]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le)
  intro e _
  rw [← Fintype.prod_sum (f e)]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    fun _ _ => list_atom ht hn P e tlt

end
end Designs.Repair
