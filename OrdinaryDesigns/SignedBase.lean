module

public import OrdinaryDesigns.Moments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {X U : Finset (Fin n)}
  {v : Face n t → ℤ} {z : Face n k → ℤ} {x : Fin n}

/-- Coefficients for the square inclusion matrix on k+t points. -/
def inverse (X : Finset (Fin n)) (v : Face n t → ℤ) (B : Face n k) : ℤ :=
  ∑ S ∈ X.powerset, if B.val ⊆ X \ S then
    (-1 : ℤ)^S.card * (moment v S / (L k t S.card : ℤ)) else 0

theorem zero_high (v : Face n t → ℤ) {S : Finset (Fin n)} (lt : t < S.card) :
    moment v S = 0 := by
  apply sum_eq_zero
  intro e he
  exact False.elim (lt.not_ge ((card_le_card (mem_filter.mp he).2).trans_eq e.property))

theorem factor (hk : t ≤ k) (v : Face n t → ℤ) (div : Integral k v)
    (S : Finset (Fin n)) :
    ((k-S.card).choose (k-t) : ℤ) * (moment v S / (L k t S.card : ℤ)) = moment v S := by
  by_cases h : S.card ≤ t
  · have eq : (k-S.card).choose (k-t) = L k t S.card := by
      rw [L,← Nat.choose_symm (show t-S.card ≤ k-S.card by omega)]
      rw [show k-S.card-(t-S.card) = k-t by omega]
    rw [eq]
    by_cases a : S.card < t
    · exact Int.mul_ediv_cancel' (div _ a)
    simp [L,show S.card = t by omega]
  simp [zero_high v (lt_of_not_ge h)]

theorem column (hk : t ≤ k) (size : X.card = k+t) (div : Integral k v)
    (e : Face n t) (S : Finset (Fin n)) (s : S ∈ X.powerset) :
    (∑ B : Face n k with e.val ⊆ B.val, if B.val ⊆ X \ S then
      (-1 : ℤ)^S.card * (moment v S / (L k t S.card : ℤ)) else 0) =
      if e.val ⊆ X \ S then (-1 : ℤ)^S.card * moment v S else 0 := by
  by_cases inc : e.val ⊆ X \ S
  · rw [ite_eq_left inc,← sum_filter,filter_filter,sum_const,nsmul_eq_mul,interval_card e _ hk inc,
      card_sdiff_of_subset (mem_powerset.mp s),size,
      show k+t-S.card-t = k-S.card by omega,mul_left_comm,factor hk v div]
  rw [ite_eq_right inc]
  exact sum_eq_zero fun B hb => ite_eq_right fun c => inc ((mem_filter.mp hb).2.trans c)

theorem alternating (e : Face n t) (inside : e.val ⊆ X) (f : Face n t) (a : f.val ⊆ X) :
    (∑ S ∈ X.powerset, if e.val ⊆ X \ S then
      (-1 : ℤ)^S.card * (if S ⊆ f.val then v f else 0) else 0) =
      if f = e then v f else 0 := by
  have eq : ((X.powerset.filter fun S => e.val ⊆ X \ S).filter fun S => S ⊆ f.val)
      = (f.val \ e.val).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_sdiff,inside,true_and]
    exact ⟨fun h => ⟨h.2,h.1.2.symm⟩,fun h => ⟨⟨h.1.trans a,h.2.symm⟩,h.1⟩⟩
  have empty : f.val \ e.val = ∅ ↔ f = e := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h
      (e.property.trans f.property.symm).le),fun h => h ▸ Subset.refl _⟩
  rw [← sum_filter]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,eq,← sum_mul,sum_powerset_neg_one_pow_card]
  simp [empty]

theorem base (hk : t ≤ k) (size : X.card = k+t) (support : On X U j v)
    (div : Integral k v) : shadow t (inverse (k := k) X v) = v := by
  funext e
  unfold shadow moment inverse
  rw [sum_comm,sum_congr rfl (column hk size div e)]
  by_cases inside : e.val ⊆ X
  case neg =>
    have a : v e = 0 := by_contra fun ne => inside (support e ne).1
    rw [a]
    exact sum_eq_zero fun S _ => ite_eq_right fun h => inside (h.trans sdiff_subset)
  have inner (S : Finset (Fin n)) :
      (if e.val ⊆ X \ S then (-1 : ℤ)^S.card * moment v S else 0) =
        ∑ f : Face n t, if e.val ⊆ X \ S then
          (-1 : ℤ)^S.card * (if S ⊆ f.val then v f else 0) else 0 := by
    by_cases s : e.val ⊆ X \ S
    · simp only [ite_eq_left s,moment,sum_filter,mul_sum]
    simp [s]
  simp_rw [inner]
  rw [sum_comm]
  have row (f : Face n t) (_ : f ∈ univ) :
      (∑ S ∈ X.powerset, if e.val ⊆ X \ S then
        (-1 : ℤ)^S.card * (if S ⊆ f.val then v f else 0) else 0) =
        if f = e then v f else 0 := by
    by_cases a : v f = 0
    · simp [a]
    exact alternating e inside f (support f a).1
  rw [sum_congr rfl row]
  simp

end
end Designs.Signed
