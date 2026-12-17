module

public import OrdinaryDesigns.PriorBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

def smaller (past : Site n → Finset (Site n)) (S : Site n) :=
  (past S).filter fun T => T.card ≤ S.card

theorem LowRun.incomparable (h : LowRun U past D K w a τ)
    (m : S ∈ U) (l : T ∈ smaller past S) :
    S ∩ T ⊂ S ∧ S ∩ T ∈ lower n S.card ∧ T ∈ prior U past (S ∩ T) := by
  obtain ⟨j,k⟩ := mem_filter.mp l
  have ne : S ∩ T ≠ S := by
    intro e
    have q := eq_of_subset_of_card_le (inter_eq_left.mp e) k
    exact h.fresh S m T j q.symm.subset
  have lt := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,ne⟩
  exact ⟨lt,mem_filter.mpr ⟨mem_univ _,card_lt_card lt⟩,
    mem_filter.mpr ⟨h.inc _ m j,inter_subset_right,S,m,lt,j⟩⟩

def cross (v : Site n → ℝ) (I S : Site n) (P : Finset (Site n)) :=
  ∑ T ∈ P, if S ∩ T = I then v (S ∪ T) else 0

theorem LowRun.pair_sum (h : LowRun U past D K w a τ) (p : ∀ T, 0 ≤ v T)
    (m : S ∈ U) :
    ∑ T ∈ smaller past S, v (S ∪ T) ≤
      ∑ I ∈ lower n S.card, if I ⊆ S then cross v I S (prior U past I) else 0 := by
  let E := smaller past S
  have decomp (T) (l : T ∈ E) :
      v (S ∪ T) = ∑ I ∈ lower n S.card, if S ∩ T = I then v (S ∪ T) else 0 := by
    have q := (h.incomparable m l).2.1
    simp [q]
  rw [sum_congr rfl decomp,sum_comm]
  apply sum_le_sum
  intro I _
  by_cases e : I ⊆ S
  · rw [ite_eq_left e,← sum_filter,cross,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => p _)
    intro T l
    obtain ⟨j,rfl⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨(h.incomparable m j).2.2,rfl⟩
  rw [ite_eq_right e]
  exact (sum_eq_zero fun T _ => ite_eq_right
    (show S ∩ T ≠ I from fun a => e (a ▸ inter_subset_left))).le

theorem LowRun.cross_sum (h : LowRun U past D K w a τ) (p : ∀ T, 0 ≤ v T)
    (sub : V ⊆ U) (eq : ∀ S ∈ V, S.card = s) :
    ∑ S ∈ V, ∑ T ∈ smaller past S, v (S ∪ T) ≤
      ∑ I ∈ lower n s, rect v I (above V I) (prior U past I) := by
  apply le_trans (sum_le_sum fun S m => h.pair_sum p (sub m))
  have fixed (S) (m : S ∈ V) :
      (∑ I ∈ lower n S.card, if I ⊆ S then cross v I S (prior U past I) else 0) =
      ∑ I ∈ lower n s, if I ⊆ S then cross v I S (prior U past I) else 0 := by rw [eq _ m]
  rw [sum_congr rfl fixed,sum_comm]
  exact le_of_eq (sum_congr rfl fun I _ => by rw [← sum_filter]; rfl)

theorem sum_above (p : ∀ I, 0 ≤ v I) (h : U ⊆ lower n t) (P : Finset (Site n)) :
    ∑ I ∈ P, mass v (above U I) ≤ 2^t * mass v U :=
  switch p id (E := U) (fun _ m => (mem_filter.mp (h m)).2.le) P

end
end Designs.Prune
