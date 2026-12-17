module

public import OrdinaryDesigns.MatchingBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}

variable {Y D J : ℕ} {F : Family n (d+1)}


variable {ι : Type} [Fintype ι] {U : ι → Family n 1} {π : ι → ℝ}
  {S : ι → Finset (Family n (d+1))}

/-- Only small point tests are needed here. -/
def SmallSurvival (Y D : ℕ) (U : ι → Family n 1) (π : ι → ℝ) :=
  ∀ R : Family n 1, R.card ≤ n/D →
    ((Y^R.card : ℕ) : ℝ) * (∑ i with R ⊆ U i, π i) ≤ 1

theorem amplify {j : ℕ} {p q : ℝ} (hj : 0 < j)
    (large : 4*J*factor d ≤ Y) (nonneg : 0 ≤ q)
    (rows : ((Y^((d+1)*j) : ℕ) : ℝ) * q ≤ 1)
    (blocks : (((n^d)^j : ℕ) : ℝ) * p ≤ (((factor d*Y^d)^j : ℕ) : ℝ) * q) :
    4 * (((J*n^d)^j : ℕ) : ℝ) * p ≤ 1 := by
  have le : 4*J^j*(factor d*Y^d)^j ≤ Y^((d+1)*j) := by
    apply le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow hj.ne' 4)))
    rw [← mul_pow,← mul_pow,pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_succ',← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ large
  rw [mul_pow J,Nat.cast_mul,← mul_assoc,mul_assoc _ _ p]
  apply (mul_le_mul_of_nonneg_left blocks (by positivity)).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) nonneg).trans rows

theorem mixture_law (hd : 0 < D) (large : 4*J*factor d ≤ Y)
    (pos : ∀ i, 0 ≤ π i) (total : ∑ i, π i = 1)
    (surv : SmallSurvival Y D U π)
    (ne : ∀ i, (S i).Nonempty)
    (ok : ∀ i, ∀ Q ∈ S i, Perfect (U i) F Q)
    (spread : ∀ i, ∀ T : Family n (d+1),
      (n^d)^T.card * ((S i).filter fun Q => T ⊆ Q).card ≤
        (factor d*Y^d)^T.card * (S i).card) :
    Sampling.TestLaw 1 J (4*(factor d*Y^d)) (2+D*(d+1))
      (Mixture.choice S) (Mixture.mass S π) := by
  refine ⟨Mixture.nonneg pos,Mixture.total ne total,
    fun z _ => (ok _ _ z.2.property).2.1,?_,?_⟩
  · intro T nt
    have b := Mixture.test pos T (fun i => spread i T) (fun _ => True) (by simp)
    rw [filter_true,total,mul_one] at b
    rw [Designs.d,Nat.add_sub_cancel,mul_assoc,mul_pow 4,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 4)).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_self_pow (card_pos.mpr nt).ne' 4
  intro T nt size
  rw [Designs.d,Nat.add_sub_cancel]
  by_cases hit : ∃ i, ∃ Q ∈ S i, T ⊆ Q
  · obtain ⟨i,Q,hq,sub⟩ := hit
    have eq := (test_covered (ok i Q hq) sub).2
    have small : (covered 1 T).card ≤ n/D := by
      rw [eq,Nat.le_div_iff_mul_le hd,Nat.mul_comm _ D,← Nat.mul_assoc]
      rw [pow_one] at size
      have cap := (Nat.le_div_iff_mul_le (by omega : 0 < 2+D*(d+1))).mp size
      rw [Nat.mul_comm] at cap
      exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans cap
    have rows := surv (covered 1 T) small
    rw [eq] at rows
    have test := Mixture.test pos T (fun i => spread i T)
      (fun i => covered 1 T ⊆ U i) (fun i Q hq sub => (test_covered (ok i Q hq) sub).1)
    exact amplify (card_pos.mpr nt) large (sum_nonneg fun i _ => pos i) rows test
  have z : (univ.filter fun i => T ⊆ Mixture.choice S i) = ∅ :=
    eq_empty_of_forall_notMem fun i h => hit ⟨_,_,i.2.property,(mem_filter.mp h).2⟩
  rw [z,sum_empty,mul_zero]
  exact zero_le_one

end
end Designs.Transversal
