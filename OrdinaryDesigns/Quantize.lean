module

public import OrdinaryDesigns.TwoScales
public import OrdinaryDesigns.Domination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l J m κ : ℕ} {p : Fin l → Family n k}


variable {ι : Type} [Fintype ι]

/-- One common denominator works for all restrictions to sets of mass at least 1/2.
An atom of weight zero is never used. -/
theorem quantize (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ c : ι → ℕ, (∀ i, (c i : ℝ) ≤ 4 * (A : ℝ) * w i) ∧
      ∀ S : Finset ι, 1 ≤ 2 * (∑ i ∈ S, w i) → A ≤ ∑ i ∈ S, c i := by
  let A := univ.sup (fun i => ⌈1 / w i⌉₊) + 1
  let c := fun i => ⌈2 * (A : ℝ) * w i⌉₊
  refine ⟨A, Nat.succ_pos _, c, ?_, ?_⟩
  · intro i
    rcases (hw i).eq_or_lt with z | pos
    · simp [c,← z]
    have h : 1 ≤ (A : ℝ) * w i := by
      apply (div_le_iff₀ pos).mp
      apply (Nat.le_ceil _).trans
      exact Nat.cast_le.mpr ((Finset.le_sup (f := fun i => ⌈1 / w i⌉₊)
        (mem_univ i)).trans (Nat.le_succ _))
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (A : ℝ) * w i)).le.trans
    apply (add_le_add le_rfl h).trans
    rw [show 2 * (A : ℝ) * w i + A * w i = 3 * A * w i by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3 : ℝ) ≤ 4) (Nat.cast_nonneg A)) pos.le
  intro S size
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  calc
    (A : ℝ) ≤ (A : ℝ) * (2 * ∑ i ∈ S, w i) := le_mul_of_one_le_right (Nat.cast_nonneg A) size
    _ = ∑ i ∈ S, 2 * (A : ℝ) * w i := by rw [← mul_sum,← mul_assoc,mul_comm _ (2 : ℝ)]
    _ ≤ ∑ i ∈ S, (c i : ℝ) := sum_le_sum fun i _ => Nat.le_ceil _

theorem repeat_on (Q : ι → Family n k) (c : ι → ℕ) (S : Finset ι) :
    ∃ p : Fin (∑ i ∈ S, c i) → Family n k, (∀ j, ∃ i ∈ S, 0 < c i ∧ p j = Q i) ∧
      ∀ T : Family n k, (univ.filter fun j => T ⊆ p j).card ≤
        ∑ i with T ⊆ Q i, c i := by
  let Ω := Σ i : S, Fin (c i.val)
  have size : Fintype.card Ω = ∑ i ∈ S, c i := by
    simp only [Ω,Fintype.card_sigma,Fintype.card_fin]
    exact sum_attach S c
  let e : Fin (∑ i ∈ S, c i) ≃ Ω := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun j => Q (e j).1.val,
    fun j => ⟨_,(e j).1.property,Nat.zero_lt_of_lt (e j).2.isLt,rfl⟩,?_⟩
  intro T
  rw [card_filter, Fintype.sum_equiv e _ (fun z => if T ⊆ Q z.1.val then 1 else 0)
    (fun _ => rfl), Fintype.sum_sigma, sum_filter]
  calc
    _ = ∑ i : S, if T ⊆ Q i.val then c i.val else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : T ⊆ Q i.val <;> simp [h]
    _ = ∑ i ∈ S, if T ⊆ Q i then c i else 0 :=
      sum_attach S (fun i => if T ⊆ Q i then c i else 0)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => Nat.zero_le _

omit [Fintype ι] in
theorem quantized_test (w : ι → ℝ) (c : ι → ℕ) (S : Finset ι)
    {A L a b : ℕ} (upper : ∀ i, (c i : ℝ) ≤ 4 * (A : ℝ) * w i)
    (size : A ≤ L) (test : 4 * (a : ℝ) * (∑ i ∈ S, w i) ≤ b) :
    a * (∑ i ∈ S, c i) ≤ b * L := by
  apply le_trans _ (Nat.mul_le_mul_left b size)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul]
  calc
    _ ≤ (a : ℝ) * (∑ i ∈ S, 4 * (A : ℝ) * w i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => upper i) (Nat.cast_nonneg _)
    _ = 4 * (a : ℝ) * (∑ i ∈ S, w i) * A := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right test (Nat.cast_nonneg A)

end
end Designs.Sampling
