module

public import OrdinaryDesigns.ApproximateDraw
public import OrdinaryDesigns.Transfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t q H M r D w l κ m : ℕ} {p : Fin l → Family n k}

/-- An arbitrary law on block families of bounded row degree. The event
may include any data witnessed by the chosen family, e.g. a common set
of residual cells and a large family of realisable words. -/
def SpreadSupply (t q H : ℕ) (P : Family n k → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Family n k) (π : ι → ℝ),
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧
    (∀ i, 0 < π i → delta t (Q i) ≤ q ∧ P (Q i)) ∧
    ∀ T : Family n k, T.Nonempty →
      4 * (((n^d k t)^T.card : ℕ) : ℝ) * (∑ i with T ⊆ Q i, π i) ≤ ((H^T.card : ℕ) : ℝ)

/-- The approximate transfer in §11. The targets may have several
blocks at the same row. The cutoff D is chosen independently of q. -/
theorem approximate (ht : t ≤ k) (tp : 1 ≤ t) (hq : 1 ≤ q)
    (hd : 1 ≤ D) (hH : 1 ≤ H) (big : 2^(κ*(q*width H M (q*D))) < n)
    {P : Family n k → Prop} (law : SpreadSupply t q H P) :
    Residual.Reliable t κ M (fun X => ∃ R, P R ∧ (R \ X).card ≤ n^t/D) := by
  obtain ⟨ι,inst,Q,π,pos,total,ok,wide⟩ := law
  obtain ⟨A,hA,c,upper,size⟩ := quantize π pos
  obtain ⟨p,mem,cnt⟩ := repeat_on Q c univ
  have len := size univ (by rw [total]; norm_num)
  have valid (j) : delta t (p j) ≤ q ∧ P (p j) := by
    obtain ⟨i,_,good,eq⟩ := mem j
    rw [eq]
    apply ok
    refine (pos i).lt_of_ne fun ne => ?_
    have z := upper i
    rw [← ne,mul_zero] at z
    exact (Nat.cast_pos.mpr good : (0 : ℝ) < c i).not_ge z
  have test : WideTests t H p := by
    intro T
    rcases eq_empty_or_nonempty T with rfl | ne
    · simp
    exact (Nat.mul_le_mul_left _ (cnt T)).trans
      (quantized_test π c _ upper len (wide T ne))
  refine (approximate_draw ht tp hq hd test hH (hA.trans len)
    (fun j => (valid j).1) big).mono ?_
  rintro X ⟨i,m⟩
  exact ⟨_,(valid i).2,m⟩

/-- For the second sample we may keep any set of successful histories of
mass at least one half. All tests are taken before the restriction. -/
theorem realise_on {ι : Type} [Fintype ι] {Q : ι → Family n k} {π : ι → ℝ}
    (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M) (hp : 1 ≤ H) (hd : 2 ≤ D)
    (big : 2^(κ*(2*width H (M*2) D)) < n)
    (law : TestLaw t (cost κ t M) H D Q π)
    (S : Finset ι) (half : 1 ≤ 2 * ∑ i ∈ S, π i) :
    Residual.Reliable t κ M (fun X => ∃ i ∈ S, 0 < π i ∧ Q i ⊆ X) := by
  obtain ⟨l,hl,p,valid,pack,wide,small⟩ := law.positions S half
  refine (two_scales ht tp mp hp hd big hl pack wide small).mono ?_
  rintro X ⟨j,h⟩
  obtain ⟨i,hi,pos,eq⟩ := valid j
  exact ⟨i,hi,pos,eq ▸ h⟩

end
end Designs.Sampling
