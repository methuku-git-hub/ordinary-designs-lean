module

public import OrdinaryDesigns.StarTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}


variable {ι : Type} [Fintype ι] {U : ι → Family n t} {π : ι → ℝ} {Y L : ℕ}

theorem restrict (π : ι → ℝ) (pos : ∀ i, 0 ≤ π i) (S : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    (∑ i : S with p i.val, π i.val) ≤ ∑ i with p i, π i := by
  rw [sum_filter,sum_filter]
  apply le_trans (le_of_eq (sum_attach S (fun i => if p i then π i else 0)))
  exact sum_le_univ_sum_of_nonneg fun i => by split; exact pos _; exact le_rfl

theorem condition (ht : 1 ≤ t) (hn : 1 ≤ n) (hy : 1 ≤ Y) (pos : ∀ i, 0 ≤ π i)
    (total : ∑ i, π i = 1) (surv : Survival (2^(3*L)*(2*Y)) U π) :
    ∃ S : Finset ι, ∃ ρ : S → ℝ, (∀ i, 0 ≤ ρ i) ∧ (∑ i, ρ i = 1) ∧
      Survival Y (fun i : S => U i.val) ρ ∧ ∀ i : S, L * delta (t-1) (U i.val) ≤ n := by
  let good := fun i => L * delta (t-1) (U i) ≤ n
  let S := univ.filter good
  let B := ∑ i ∈ S, π i
  have big : 1 ≤ 2*B := by
    have err := bad_mass ht hn (by omega : 1 ≤ 2*Y) pos surv
    have eq := (sum_filter_add_sum_filter_not (s := univ) good π).trans total
    change B + (∑ i with ¬ L * delta (t-1) (U i) ≤ n, π i) = 1 at eq
    linarith
  have p : 0 < B := by linarith
  let ρ := fun i : S => π i.val / B
  have norm : ∑ i, ρ i = 1 := by
    unfold ρ
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,show (∑ i : S, π i.val) = B from sum_attach S π,div_self p.ne']
  refine ⟨S,ρ,fun i => div_nonneg (pos i.val) p.le,norm,?_,fun i => (mem_filter.mp i.property).2⟩
  intro R
  rcases eq_empty_or_nonempty R with rfl | ne
  · simpa using norm.le
  have coeff : 2*Y^R.card ≤ (2^(3*L)*(2*Y))^R.card := by
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (3*L))) R.card)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (card_pos.mpr ne).ne' _)
  have one := restrict π pos S (fun i => R ⊆ U i)
  unfold ρ
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ p,one_mul]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [← mul_assoc]
  apply le_trans _ big
  apply le_trans _ (surv R)
  have h : (2 : ℝ) * ((Y^R.card : ℕ) : ℝ) ≤ (((2^(3*L)*(2*Y))^R.card : ℕ) : ℝ) :=
    by exact_mod_cast coeff
  exact mul_le_mul h one (sum_nonneg fun _ _ => pos _) (Nat.cast_nonneg _)

end
end Designs.Extension
