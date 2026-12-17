module

public import OrdinaryDesigns.ManyRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] {p δ : ℝ} {d l : ℕ}

omit [Nonempty α] in
theorem chance_and {P Q : α → Prop} :
    chance (fun x => P x ∧ Q x) = 𝔼 x, bit (P x)*bit (Q x) := by
  apply expect_congr rfl
  intro x _
  by_cases hp : P x <;> simp [hp,bit]

omit [Nonempty α] in
theorem chance_or (P Q : α → Prop) :
    chance (fun x => P x ∨ Q x) = chance P + chance Q - chance (fun x => P x ∧ Q x) := by
  unfold chance
  rw [← expect_add_distrib,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,bit]

def missed (A : α → Prop) (l : ℕ) (x : Fin d → α) :=
  ∀ i : Fin d, i.val < l → ¬ A (x i)

theorem chance_miss (A : α → Prop) (ld : l ≤ d) :
    chance (missed (d := d) A l) = (1-chance A)^l := by
  induction l with
  | zero => simp [chance,missed,bit]
  | succ l ih =>
    let j : Fin d := ⟨l,ld⟩
    have eq (x : Fin d → α) (u : α) :
        bit (missed A (l+1) (Function.update x j u)) =
          bit (missed A l x) * (1 - bit (A u)) := by
      have iff : missed A (l+1) (Function.update x j u) ↔ missed A l x ∧ ¬ A u := by
        constructor
        · intro h
          refine ⟨fun i hi => ?_,by simpa using h j (Nat.lt_succ_self l)⟩
          have ne : i ≠ j := fun e => hi.ne (congrArg Fin.val e)
          simpa [Function.update_of_ne ne] using h i (by omega)
        rintro ⟨p,q⟩ i hi
        by_cases ne : i = j
        · simpa [ne] using q
        rw [Function.update_of_ne ne]
        exact p i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun e => ne (Fin.ext e))
      rw [propext iff]
      by_cases b : A u <;> simp [bit,b]
    rw [pow_succ,← ih (by omega)]
    unfold chance
    rw [resample (fun x => bit (missed A (l+1) x)) j]
    simp only [eq,← mul_expect,expect_sub_distrib,Fintype.expect_const,← expect_mul]

omit [Nonempty α] in
theorem index_second (P : β → α → Prop) (same : ∀ e, chance (P e) = p)
    (joint : ∀ e f, e ≠ f → chance (fun x => P e x ∧ P f x) ≤ (1+δ)*p^2)
    (hd : 0 ≤ δ) :
    (𝔼 x, (∑ e, bit (P e x))^2) ≤
      Fintype.card β * p + (Fintype.card β : ℝ)^2 * ((1+δ)*p^2) := by
  have each (e f : β) (_ : f ∈ univ) :
      (𝔼 x, bit (P e x)*bit (P f x)) ≤ (if f = e then p else 0) + (1+δ)*p^2 := by
    rw [← chance_and]
    by_cases ef : f = e
    · simp only [ef,and_self,ite_true,same]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right ef,zero_add]
    exact joint e f (Ne.symm ef)
  conv => lhs; arg 2; ext x; rw [sq]
  simp only [sum_mul,mul_sum,expect_sum_comm]
  rw [sum_comm]
  apply (sum_le_sum (fun e _ => sum_le_sum (each e))).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem none_bound (P : β → α → Prop) (same : ∀ e, chance (P e) = p)
    (joint : ∀ e f, e ≠ f → chance (fun x => P e x ∧ P f x) ≤ (1+δ)*p^2)
    (hd : 0 ≤ δ) (pos : 0 < (Fintype.card β : ℝ)*p) :
    chance (fun x => ¬ ∃ e, P e x) ≤ ((Fintype.card β : ℝ)*p)⁻¹ + δ := by
  let Z := fun x => ∑ e, bit (P e x)
  let M := (Fintype.card β : ℝ)*p
  have first : (𝔼 x, Z x) = M := by
    unfold Z
    rw [expect_sum_comm]
    change ∑ e, chance (P e) = M
    simp [same,M]
  have s := index_second P same joint hd
  have point (x : α) (_ : x ∈ univ) :
      bit (¬ ∃ e, P e x)*M^2 ≤ (Z x)^2 - 2*M*Z x + M^2 := by
    by_cases b : ∃ e, P e x
    · rw [bit_no (not_not.mpr b),zero_mul]
      nlinarith only [sq_nonneg (Z x-M)]
    have z : Z x = 0 := sum_eq_zero fun e _ => bit_no fun h => b ⟨e,h⟩
    rw [bit_yes b,z]; simp
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  have h := expect_le_expect point
  rw [← expect_mul,expect_add_distrib,expect_sub_distrib,← mul_expect,first,Fintype.expect_const] at h
  apply h.trans
  have hh : (𝔼 x, (Z x)^2) ≤ M + M^2*(1+δ) := by
    apply s.trans_eq
    unfold M; ring
  change _ ≤ (M⁻¹ + δ) * M^2
  rw [add_mul,inv_mul_eq_div, sq M, mul_div_cancel_left₀ _ (ne_of_gt pos)]
  linarith

end
end Designs.Draw
