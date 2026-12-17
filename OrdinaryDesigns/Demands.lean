module

public import OrdinaryDesigns.Incidence
public import OrdinaryDesigns.Lists
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
noncomputable section

variable {n k t j v m J K : ℕ}

def remaining (v : ℕ) (D : Family n k) (e : Face n t) := v - degree D e.val

def Divisible (k : ℕ) (g : Face n t → ℕ) : Prop :=
  ∀ j < t, ∀ U : Face n j, L k t j ∣ ∑ e : Face n t with U.val ⊆ e.val, g e

theorem remaining_divisible {D : Family n k} (adm : Admissible n k t v)
    (load : delta t D ≤ v) : Divisible k (remaining (t := t) v D) := by
  intro j hj U
  have eq : (∑ e : Face n t with U.val ⊆ e.val, remaining v D e) +
      degree D U.val * L k t j = v * (n-j).choose (t-j) := by
    rw [← flag_count D U hj.le, ← sum_add_distrib]
    have every (e : Face n t) (_ : e ∈ (univ : Family n t).filter fun e => U.val ⊆ e.val) :
        remaining v D e + degree D e.val = v :=
      Nat.sub_add_cancel ((degree_le_delta D e).trans load)
    rw [sum_const_nat every, Nat.mul_comm]
    exact congrArg (v * ·) (full_degree U hj.le)
  have dvd := adm j hj
  rw [← eq] at dvd
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left _ _)).mpr dvd

theorem covered_delta (ht : 1 ≤ t) (hkt : t ≤ k) (D : Family n k) :
    delta (t-1) (covered t D) ≤ delta (t-1) D * (d k t + 1) := by
  have eq : L k t (t-1) = d k t + 1 := by
    unfold L d
    rw [show t - (t-1) = 1 by omega, Nat.choose_one_right]
    omega
  apply Finset.sup_le
  intro U _
  have b := covered_degree_le (t := t) D U (Nat.sub_le _ _)
  rw [eq] at b
  exact b.trans (Nat.mul_le_mul_right _ (degree_le_delta D U))

theorem load_union {S P : Family n k} (hv : 1 ≤ v) (load : delta t S ≤ v)
    (pack : IsPacking t P) (rows : Disjoint (covered t S) (covered t P)) :
    delta t (S ∪ P) ≤ v := by
  apply Finset.sup_le
  intro e _
  unfold degree
  rw [filter_union]
  apply (card_union_le _ _).trans
  change degree S e.val + degree P e.val ≤ v
  have hs := (degree_le_delta S e).trans load
  have hp := (degree_le_delta P e).trans (show delta t P ≤ 1 from pack)
  by_cases h : 0 < degree S e.val
  · have h0 : ¬ 0 < degree P e.val := fun pos => disjoint_left.mp rows
      (mem_filter.mpr ⟨mem_univ e, h⟩) (mem_filter.mpr ⟨mem_univ e, pos⟩)
    omega
  · omega

theorem remaining_off {S P : Family n k} {e : Face n t}
    (he : e ∉ covered t S ∪ covered t P) : remaining v (S ∪ P) e = v := by
  have hs : ¬ 0 < degree S e.val :=
    fun h => he (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hp : ¬ 0 < degree P e.val :=
    fun h => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hle : degree (S ∪ P) e.val ≤ degree S e.val + degree P e.val := by
    unfold degree
    rw [filter_union]
    exact card_union_le _ _
  unfold remaining
  omega

/-- Integer form of the deterministic estimates for Proposition 9. -/
theorem demand_bounds {F S P : Family n k} (ht : 1 ≤ t) (hkt : t ≤ k) (hv : 1 ≤ v)
    (adm : Admissible n k t v) (seed : SeedBounds t v J K S F)
    (pack : IsPacking t P) (small : J * delta (t-1) P ≤ n)
    (rows : Disjoint (covered t S) (covered t P)) :
    let U := covered t S ∪ covered t P
    let D := S ∪ P
    (∀ e : Face n t, remaining v D e ≤ v) ∧
    (∀ e : Face n t, e ∉ U → remaining v D e = v) ∧
    Divisible k (remaining (t := t) v D) ∧
    J * K * delta (t-1) U ≤ n + K * n * (d k t + 1) ∧
    J * K * delta t (F ∪ D) ≤ 2 * B n k t + J * K * v := by
  have load := load_union hv seed.2.1 pack rows
  refine ⟨fun _ => Nat.sub_le _ _, fun _ he => remaining_off he,
    remaining_divisible adm load, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
    rw [Nat.mul_add]
    refine Nat.add_le_add seed.2.2.1 ?_
    apply (Nat.mul_le_mul_left _ (covered_delta ht hkt P)).trans
    rw [← Nat.mul_assoc, Nat.mul_comm J K, Nat.mul_assoc K J]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K small)
  · apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add seed.2.2.2 (Nat.mul_le_mul_left _ load)

/-- Reassemble the simple design after solving the residual problem.
The new blocks must avoid both the forbidden family and the used blocks. -/
theorem assemble {F S P R : Family n k} {A : Set (Family n k)} {x : Lists n k t m}
    (hv : 1 ≤ v) (load : delta t (S ∪ P) ≤ v)
    (hs : Disjoint S F) (hp : P ∈ A) (hpF : Disjoint P F)
    (fresh : Disjoint R (F ∪ (S ∪ P)))
    (solved : ∀ e : Face n t, degree R e.val = remaining v (S ∪ P) e)
    (sample : P ∪ R ⊆ seen x) :
    Completes v A S F x ((S ∪ P) ∪ R) := by
  obtain ⟨hrf, hr⟩ := disjoint_union_right.mp fresh
  refine ⟨⟨hv, ?_⟩, subset_union_left.trans subset_union_left,
    ⟨P, hp, subset_union_right.trans subset_union_left⟩,
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hs, hpF⟩, hrf⟩, ?_⟩
  · intro e
    rw [degree_union hr.symm, solved e, remaining,
      Nat.add_sub_of_le ((degree_le_delta _ e).trans load)]
  · intro T hT
    obtain ⟨h, hn⟩ := mem_sdiff.mp hT
    apply sample
    rw [mem_union] at h ⊢
    exact h.imp_left fun h' => (mem_union.mp h').resolve_left hn

end
end Designs
