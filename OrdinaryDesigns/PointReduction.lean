module

public import OrdinaryDesigns.PointHost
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

variable {A : Family n 1} {F : Family n (d+1)}

theorem parameters (hd : 1 ≤ D) (big : D ≤ Y) (hn : 24*Y ≤ n)
    (few : 8*D*(n-A.card) ≤ n) :
    ∃ r, 3*Y*r ≤ A.card ∧ n ≤ 4*Y*r ∧ ∀ R ∈ A.powersetCard r, Dense D (A \ R) := by
  let q := n / (4*Y)
  have le : 4*Y*q ≤ n := Nat.mul_div_le _ _
  have lt : n < 4*Y*(q+1) := by
    have p : 0 < 4*Y := by omega
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self q) |>.trans_eq (Nat.mul_comm _ _)
  have sparse : 8*(n-A.card) ≤ n := (Nat.mul_le_mul_right _
    (by omega : 8 ≤ 8*D)).trans few
  rw [Nat.mul_assoc] at le few
  refine ⟨q+1,?_,lt.le,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_succ]; omega
  intro R hR
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hR
  apply dense
  rw [card_sdiff_of_subset sub,eq]
  apply (Nat.mul_le_mul_left _ (show n-(A.card-(q+1)) ≤ n-A.card+(q+1) by omega)).trans
  rw [Nat.mul_add]
  have cmp := Nat.mul_le_mul_right (q+1) big
  rw [Nat.mul_succ Y] at cmp
  omega

theorem from_uniform (hy : 1 ≤ Y) (hn : 3 ≤ n) (small : 3*Y*r ≤ A.card)
    (enough : n ≤ 4*Y*r)
    (step : ∀ R ∈ A.powersetCard r, Reliable 1 κ (M+1) (Leftovers (3*Y) (A \ R) F)) :
    Reliable 1 κ M (MatchingData Y 1 (loadOf A) F) := by
  have ne : (A.powersetCard r).Nonempty := by
    apply card_pos.mp
    rw [card_powersetCard]
    exact Nat.choose_pos ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3*Y)).trans small)
  apply (many_inputs ne hn (fun R => Leftovers (3*Y) (A \ R) F) step).mono
  intro X h
  exact matching hy small enough (filter_subset _ _) h fun i => (mem_filter.mp i.property).2

/-- The all-set survival estimate at strength one suffices, with a
single extra power of n in its initial failure estimate. -/
theorem matching_of_nibble (h : Nibble (d+1) 1 κ (M+1)) : MatchingNibble d κ M := by
  intro Y₀
  obtain ⟨D,hd,ok⟩ := h
  let Y := Y₀ + D
  have hy : 1 ≤ Y := by unfold Y; omega
  obtain ⟨n₀,go⟩ := ok (3*Y) (by omega)
  refine ⟨Y,1,8*D,Nat.le_add_right _ _,le_rfl,by omega,n₀+24*Y,?_⟩
  intro n hn U hu g one off F hf
  have few := (Nat.mul_le_mul_left _ (missing off)).trans hu
  obtain ⟨r,small,enough,denseG⟩ := parameters hd (show D ≤ Y from Nat.le_add_left _ _)
    (by omega) few
  rw [← load one]
  apply from_uniform hy (by omega) small enough
  intro R hR
  exact go n (by omega) _ (denseG R hR) F
    ((Nat.mul_le_mul_right _ (show D ≤ 8*D by omega)).trans hf)

end
end Designs.Protect
