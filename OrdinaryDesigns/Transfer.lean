module

public import OrdinaryDesigns.Quantize
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l J m κ : ℕ} {p : Fin l → Family n k}


variable {ι : Type} [Fintype ι] {Q : ι → Family n k} {π : ι → ℝ}

/-- A law on labels, each specifying a packing. Only nonempty tests pay the
factor four for restriction and rounding. The label may encode other data. -/
structure TestLaw (t J H D : ℕ) (Q : ι → Family n k) (π : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ π i
  total : ∑ i, π i = 1
  pack : ∀ i, 0 < π i → IsPacking t (Q i)
  wide : ∀ T : Family n k, T.Nonempty →
    4 * (((n^d k t)^T.card : ℕ) : ℝ) * (∑ i with T ⊆ Q i, π i) ≤ ((H^T.card : ℕ) : ℝ)
  small : ∀ T : Family n k, T.Nonempty → T.card ≤ n^t/D →
    4 * (((J*n^d k t)^T.card : ℕ) : ℝ) * (∑ i with T ⊆ Q i, π i) ≤ 1

theorem TestLaw.positions (law : TestLaw t J H D Q π)
    (S : Finset ι) (half : 1 ≤ 2 * ∑ i ∈ S, π i) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ j, ∃ i ∈ S, 0 < π i ∧ p j = Q i) ∧
      (∀ j, IsPacking t (p j)) ∧ WideTests t H p ∧ SmallTests t J (n^t/D) p := by
  obtain ⟨A,hA,c,upper,size⟩ := quantize π law.pos
  obtain ⟨p,mem,cnt⟩ := repeat_on Q c S
  have valid (j) : ∃ i ∈ S, 0 < π i ∧ p j = Q i := by
    obtain ⟨i,h,good,eq⟩ := mem j
    refine ⟨i,h,(law.pos i).lt_of_ne ?_,eq⟩
    intro ne
    have z := upper i
    rw [← ne,mul_zero] at z
    exact (Nat.cast_pos.mpr good : (0 : ℝ) < c i).not_ge z
  refine ⟨_,hA.trans (size S half),p,valid,?_,?_,?_⟩
  · intro j
    obtain ⟨i,_,pos,eq⟩ := valid j
    exact eq.symm ▸ law.pack i pos
  · intro T
    rcases eq_empty_or_nonempty T with rfl | ne
    · simp
    exact (Nat.mul_le_mul_left _ (cnt T)).trans
      (quantized_test π c _ upper (size S half) (law.wide T ne))
  intro T lt
  rcases eq_empty_or_nonempty T with rfl | ne
  · simp
  apply (Nat.mul_le_mul_left _ (cnt T)).trans
  have test := quantized_test (b := 1) (a := (J*n^d k t)^T.card) π c
    (univ.filter fun i => T ⊆ Q i) upper (size S half) (by simpa using law.small T ne lt)
  rwa [one_mul] at test

/-- A version of the transfer argument of §6 for the independent row lists.
It retains the entire label and controls the successful output measure. -/
theorem transfer (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M) (hp : 1 ≤ H) (hd : 2 ≤ D)
    (big : 2^(κ*(2*width H (M*2) D)) < n) (size : n ≤ 2^(κ*m))
    (law : TestLaw t (cost κ t M) H D Q π) :
    Controlled (fun (x : Lists n k t m) i => 0 < π i ∧ Q i ⊆ seen x) π (n^M) := by
  apply controlled_of_half _ _ _ law.pos law.total
  intro S half
  obtain ⟨l,hl,p,valid,pack,wide,small⟩ := law.positions S half
  have err := two_scales ht tp mp hp hd big hl pack wide small m size
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) err
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx ⊢
  rintro ⟨j,hj⟩
  obtain ⟨i,hi,pos,eq⟩ := valid j
  exact hx ⟨i,hi,pos,eq ▸ hj⟩

theorem realise (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M) (hp : 1 ≤ H) (hd : 2 ≤ D)
    (big : 2^(κ*(2*width H (M*2) D)) < n)
    (law : TestLaw t (cost κ t M) H D Q π) :
    Residual.Reliable t κ M (fun G => ∃ i, 0 < π i ∧ Q i ⊆ G) := by
  intro m size
  obtain ⟨bad,count,u,ok,rows⟩ := transfer ht tp mp hp hd big size law
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) count
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx
  by_contra ne
  have full := rows x
  rw [ite_eq_right ne] at full
  have z : ∑ i, u x i = 0 := sum_eq_zero fun i _ =>
    le_antisymm (le_of_not_gt fun pos => hx ⟨i,ok.legal x i pos⟩) (ok.pos _ _)
  exact zero_ne_one (z.symm.trans full)

end
end Designs.Sampling
