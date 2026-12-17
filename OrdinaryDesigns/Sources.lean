module

public import OrdinaryDesigns.Routes
public import OrdinaryDesigns.Mixture
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}


variable {ι : Type} [Fintype ι] {S : ι → Finset (Family n k)} {π : ι → ℝ}
  {U : ι → Family n t} {Y J : ℕ}

/-- Joint survival of any specified set of rows, conditional on the data
already exposed. -/
def Survival (Y : ℕ) (U : ι → Family n t) (π : ι → ℝ) :=
  ∀ R : Family n t, ((Y^R.card : ℕ) : ℝ) * (∑ i with R ⊆ U i, π i) ≤ 1

omit [Fintype ι] in
/-- Each tested block has a unique row outside P. If any test is possible,
these source rows are distinct and must survive in every realisation of the test. -/
theorem sources (dj : ∀ i, Disjoint (U i) P) (ok : ∀ i, ∀ Q ∈ S i, Routed P (U i) F Q)
    (T : Family n k) (hit : ∃ i, ∃ Q ∈ S i, T ⊆ Q) :
    ∃ R : Family n t, R.card = T.card ∧ ∀ i, ∀ Q ∈ S i, T ⊆ Q → R ⊆ U i := by
  obtain ⟨i,Q,hq,sub⟩ := hit
  have valid := ok i Q hq
  have sel (B : T) : ∃ e ∈ U i, Through P e B.val := valid.trace _ (sub B.property)
  let s (B : T) := (sel B).choose
  have atB (B : T) : (s B).val ⊆ B.val.val := (sel B).choose_spec.2.1
  have inj : Function.Injective s := by
    intro B D eq
    exact Subtype.ext (card_le_one.mp ((degree_le_delta Q (s B)).trans valid.pack)
      _ (mem_filter.mpr ⟨sub B.property,atB B⟩)
      _ (mem_filter.mpr ⟨sub D.property,by rw [eq]; exact atB D⟩))
  refine ⟨univ.image s,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe],?_⟩
  intro j Q' hq' sub' e he
  obtain ⟨B,_,rfl⟩ := mem_image.mp he
  obtain ⟨f,hf,through⟩ := (ok j Q' hq').trace _ (sub' B.property)
  have eq := (through.2 (s B) (atB B)).resolve_right
    (disjoint_left.mp (dj i) (sel B).choose_spec.1)
  exact eq.symm ▸ hf

theorem joint (pos : ∀ i, 0 ≤ π i) (surv : Survival Y U π)
    (dj : ∀ i, Disjoint (U i) P) (ok : ∀ i, ∀ Q ∈ S i, Routed P (U i) F Q)
    (spread : ∀ i, Branch.Spread r (S i)) (T : Family n k) :
    (((Y*r)^T.card : ℕ) : ℝ) *
      (∑ z with T ⊆ Mixture.choice S z, Mixture.mass S π z) ≤ 1 := by
  by_cases hit : ∃ i, ∃ Q ∈ S i, T ⊆ Q
  · obtain ⟨R,size,force⟩ := sources dj ok T hit
    have test := Mixture.test (b := 1) (a := r^T.card) pos T
      (fun i => by rw [one_mul]; exact spread i T) (fun i => R ⊆ U i) force
    rw [Nat.cast_one,one_mul] at test
    rw [mul_pow,Nat.cast_mul,mul_assoc]
    apply (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _)).trans
    simpa only [size] using surv R
  have zero : (univ.filter fun z => T ⊆ Mixture.choice S z) = ∅ :=
    eq_empty_of_forall_notMem fun z h => hit ⟨z.1,z.2.val,z.2.property,(mem_filter.mp h).2⟩
  rw [zero,sum_empty,mul_zero]
  exact zero_le_one

theorem gain {a b : ℕ} {x : ℝ} (pos : 0 ≤ x) (p : 0 < r)
    (small : 4*a ≤ b) (raw : ((b^r : ℕ) : ℝ) * x ≤ 1) :
    4 * ((a^r : ℕ) : ℝ) * x ≤ 1 := by
  have le : 4*a^r ≤ b^r := by
    apply le_trans _ (Nat.pow_le_pow_left small r)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow p.ne' _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le :
    (4 : ℝ) * ((a^r : ℕ) : ℝ) ≤ ((b^r : ℕ) : ℝ)) pos).trans raw

end
end Designs.Extension
