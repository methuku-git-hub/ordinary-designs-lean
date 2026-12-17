module

public import OrdinaryDesigns.NeighborWitness
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

theorem union_card {ι : Type} (law : Balanced G F w) (E : Event n k t m)
    (S : Finset ι) (P : ι → Event n k t m)
    (sub : ∀ x z, E x z → ∃ i ∈ S, P i x z)
    {C p : ℝ} (size : (S.card : ℝ) ≤ C) (pos : 0 ≤ p)
    (tail : ∀ i ∈ S, prob w (P i) ≤ p) : prob w E ≤ C*p := by
  apply (union law E S P sub).trans
  apply (sum_le_sum tail).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size pos

theorem power_pay (l : ℕ) : ((2^l:ℕ):ℝ) ≤ exp l := by
  have le : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have eq := exp_nat_mul 1 l
  rw [mul_one] at eq
  rw [eq,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by norm_num) le _

theorem power_exact {l : ℕ} (s : ℕ) (p : 0 < l) : ((l^s:ℕ):ℝ) = exp (s*log l) := by
  rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr p),Nat.cast_pow]

def cost (k t m : ℕ) (a : ℝ) := (exp |a| + 1)*b k t + log m - rate a * m / 2

theorem root_tail (ht : t ≤ k) (hn : k ≤ n) (mp : 0 < m) (law : Balanced G F w)
    (s : ℕ) (a : ℝ) (e : Face n t) :
    prob w (fun (x : Lists n k t m) z =>
      s*b k t < (adjacent (marked G a x z) (sample x z) e).card) ≤
      exp (cost k t m a * s) := by
  let event := fun (R : Family n k) (S : Family n t) (x : Lists n k t m) z =>
    R ⊆ sample x z ∧ S ⊆ marked G a x z
  let P := fun R x z => ∃ S ∈ rowTests s G R, event R S x z
  let r := (exp |a| * b k t + log m - log (B n k t)) * s - rate a * (m/2*(s:ℝ))
  let p := exp ((s*b k t:ℕ):ℝ) * exp r
  have inner (R : Family n k) (hR : R ∈ rootTests k s e) : prob w (P R) ≤ p := by
    apply union_card law _ _ (event R) (fun _ _ h => h)
      ((Nat.cast_le.mpr (row_card hR G)).trans (power_pay _)) (exp_pos r).le
    intro S hS
    obtain ⟨inc,card⟩ := mem_powersetCard.mp hS
    have tail := joint_tail ht hn mp law R (inc.trans inter_subset_right) a
    rw [(mem_powersetCard.mp hR).2,card] at tail
    exact tail
  have bpos : 0 < B n k t := Nat.choose_pos (by unfold d; omega)
  apply le_trans (union_card law _ _ P ?_
    ((Nat.cast_le.mpr (root_card ht s e)).trans_eq (power_exact s bpos))
    (show 0 ≤ p from mul_nonneg (exp_pos _).le (exp_pos _).le) inner)
  · unfold cost p r
    rw [← exp_add,← exp_add,Nat.cast_mul]
    exact le_of_eq (congrArg exp (by ring))
  intro x z wide
  obtain ⟨R,hr,sz,S,hs,card,sub⟩ := small_witness wide
  have inc : R ⊆ sample x z := hr.trans (filter_subset _ _)
  exact ⟨R,mem_powersetCard.mpr ⟨hr.trans (filter_subset_filter _ (subset_univ _)),sz⟩,
    S,mem_powersetCard.mpr ⟨subset_inter hs (sub.trans (filter_subset _ _)),card⟩,inc,sub⟩

end
end Designs.Thin
