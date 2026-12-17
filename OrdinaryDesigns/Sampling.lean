module

public import OrdinaryDesigns.Fragments
public import OrdinaryDesigns.Marked
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t κ J m l : ℕ}

/-- A direct, finite packing-sampling theorem. There is no lower bound
on n beyond positivity and no upper bound on the list length. -/
theorem sampling_bound (ht : t ≤ k) (hn : 0 < n)
    (a D : ℕ) (ha : a = 2^(κ*(k+2))) (hd : D = 2*a)
    (large : (2 * (16 * D)^2)^D ≤ J) : SamplingAt n k t κ J := by
  intro m sz l hl p pack spread
  have init : Fragments p ∅ (n^k) := by
    refine ⟨univ,p,by simp,fun _ _ => Subset.refl _,?_,fun i _ => ⟨i,subset_union_right⟩⟩
    intro i _
    exact (card_le_univ _).trans ((face_count n k).le.trans (Nat.choose_le_pow _ _))
  have grow : 1 ≤ a := ha.symm ▸ Nat.two_pow_pos _
  have bound := decay (m := m) ht hl hd grow large (fun T _ => spread T) pack init
  have power : n^k * n^2 ≤ a^m := by
    rw [ha,← pow_add, ← pow_mul]
    have z := Nat.pow_le_pow_left sz (k+2)
    rw [← pow_mul, Nat.mul_assoc, Nat.mul_comm m, ← Nat.mul_assoc] at z
    exact z
  have count : misses p ∅ t m =
      univ.filter fun x : Lists n k t m => ¬∃ i, p i ⊆ seen x := by
    ext
    simp [misses]
  rw [count] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) hn)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ power).trans bound

/-- The sampling input to Lemma 4, proved directly on the independent lists. -/
theorem sample_packing : SamplePacking := by
  intro k t κ hk _ _
  let a := 2^(κ*(k+2))
  let D := 2*a
  exact ⟨(2 * (16 * D)^2)^D, fun _ hJ =>
    ⟨1,fun _ hn => sampling_bound hk.le hn a D rfl rfl hJ⟩⟩

theorem independent_of_residual (residual : SolveResidual) : IndependentLists :=
  independent_of_sampling_and_residual sample_packing residual

/-- The two remaining inputs for Lemma 2. -/
theorem prescribing_of_residual_and_reserve (residual : SolveResidual)
    (reserve : ReservePositions) : Prescribing :=
  prescribing_of_three_inputs sample_packing residual reserve

end
end Designs
