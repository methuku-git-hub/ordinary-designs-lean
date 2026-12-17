module

public import OrdinaryDesigns.ProtectedSets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Protect
open Finset Residual Extension Transversal
open scoped Classical
noncomputable section

variable {n k t d r K Y D κ M : ℕ} {G R : Family n t}

theorem conditional_cost {ι : Type} [Fintype ι] {U : ι → Family n t} {π : ι → ℝ}
    (h : Survival K U π) (R A : Family n t) :
    ((K^R.card : ℕ):ℝ) * (∑ i with R ⊆ A ∪ U i, π i) ≤ ((K^(R ∩ A).card:ℕ):ℝ) := by
  have eq : (univ.filter fun i => R ⊆ A ∪ U i) = univ.filter fun i => R \ A ⊆ U i := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact fun sub _ he => (mem_union.mp (sub (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
    intro sub e he
    by_cases ha : e ∈ A
    · exact mem_union_left _ ha
    exact mem_union_right _ (sub (mem_sdiff.mpr ⟨he,ha⟩))
  have cnt : K^R.card = K^(R ∩ A).card * K^(R \ A).card := by
    rw [← pow_add,card_inter_add_card_sdiff]
  rw [eq,cnt,Nat.cast_mul,mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h _)

variable {S : Finset (Family n t)} {ι : S → Type} [∀ i, Fintype (ι i)]
    {U : ∀ i, ι i → Family n t} {π : ∀ i, ι i → ℝ}

def left (U : ∀ i, ι i → Family n t) (a : Σ i, ι i) := a.1.val ∪ U a.1 a.2

def wt (π : ∀ i, ι i → ℝ) (a : Σ i, ι i) := π a.1 a.2 / S.card

theorem sum_div {α : Type} {T : Finset α} {f : α → ℝ} {d : ℝ} :
    (∑ i ∈ T, f i) / d = ∑ i ∈ T, f i / d := by
  simp only [div_eq_mul_inv,sum_mul]

theorem wt_total (ne : S.Nonempty) (norm : ∀ i, ∑ j, π i j = 1) :
    ∑ a, wt π a = 1 := by
  have p : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  simp only [wt,Fintype.sum_sigma,← sum_div,norm,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,mul_one,div_self p.ne']

theorem test (hk : 1 ≤ K) (small : K*r ≤ G.card) (sub : S ⊆ G.powersetCard r)
    (surv : ∀ i, Survival K (U i) (π i)) (R : Family n t) :
    ((K^R.card : ℕ):ℝ) * (∑ a with R ⊆ left U a, wt π a) ≤
      ((2^R.card * (G.powersetCard r).card:ℕ):ℝ) / S.card := by
  rw [sum_filter,Fintype.sum_sigma]
  have row (i : S) :
      (∑ j : ι i, if R ⊆ left U ⟨i,j⟩ then wt π ⟨i,j⟩ else 0) =
        (∑ j with R ⊆ i.val ∪ U i j, π i j) / S.card := by
    rw [sum_filter,sum_div]
    exact sum_congr rfl fun j _ => by
      by_cases h : R ⊆ i.val ∪ U i j
      · rw [ite_eq_left (show R ⊆ left U ⟨i,j⟩ from h),ite_eq_left h]; rfl
      rw [ite_eq_right (show ¬ R ⊆ left U ⟨i,j⟩ from h),ite_eq_right h,zero_div]
  simp only [row,← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply (sum_le_sum (fun i _ => conditional_cost (surv i) R i.val)).trans
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  rw [show (∑ i : S, K^(R ∩ i.val).card) = ∑ A ∈ S, K^(R ∩ A).card from
    sum_attach S (fun A => K^(R ∩ A).card)]
  exact average_cost hk small sub R

end
end Designs.Protect
