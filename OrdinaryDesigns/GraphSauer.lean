module

public import OrdinaryDesigns.WordSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace Designs.Words
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [Fintype α] {E T : Finset (α × α)} {U : Finset ι}
  {L : Finset (ι → α)} {z : α}

theorem section_weight (tree : Tree E T univ) (p : 2 ≤ Fintype.card α)
    (fix : Fixed U z L) :
    (L.card : ℝ) ≤ (Fintype.card α : ℝ)^U.card *
      pr U (1 / Fintype.card α) (Cert E U L) := by
  let q := (Fintype.card α : ℝ)
  have p₂ : (2:ℝ) ≤ q := by unfold q; exact_mod_cast p
  have pos : 0 < q := by linarith
  have a : 0 ≤ 1/q := by positivity
  have b : 1/q ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  change (L.card : ℝ) ≤ q^U.card * pr U (1/q) (Cert E U L)
  induction U using Finset.induction_on generalizing L with
  | empty =>
    have le : L.card ≤ 1 := by
      apply card_le_one.mpr
      intro v hv w hw
      exact funext fun j => (fix v hv j (notMem_empty _)).trans (fix w hw j (notMem_empty _)).symm
    by_cases ne : L.Nonempty
    · obtain ⟨w,h⟩ := ne
      have c : Cert E ∅ L ∅ :=
        ⟨fun _ => (z,z),by simp,fun _ => ⟨w,h,by simp⟩⟩
      simpa [c] using (show (L.card : ℝ) ≤ 1 by exact_mod_cast le)
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg pos.le _) (pr_nonneg a b _ _)
  | @insert i U out ih =>
    let P := Cert E (insert i U) L
    let f := q^U.card * pr U (1/q) P
    let g := q^U.card * pr U (1/q) (fun S => P (insert i S))
    have left (e) (he : e ∈ T) : ((eitherEnd L i z e).card : ℝ) ≤ f := by
      have fixed : Fixed U z (eitherEnd L i z e) := by
        intro w hw
        obtain ⟨h,c⟩ := mem_filter.mp hw
        apply shorter fix w h
        exact c.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)
      apply (ih fixed).trans
      exact mul_le_mul_of_nonneg_left (pr_mono a b
        (fun _ sub c => lift_either out sub (tree.sub he) c)) (pow_nonneg pos.le _)
    have right : ((allEnds L i z).card : ℝ) ≤ g := by
      have fixed : Fixed U z (allEnds L i z) := by
        intro w hw
        obtain ⟨h,c⟩ := mem_filter.mp hw
        exact shorter fix w h ⟨z,c (mem_univ _)⟩
      apply (ih fixed).trans
      exact mul_le_mul_of_nonneg_left (pr_mono a b (fun _ _ c => lift_all out c))
        (pow_nonneg pos.le _)
    have cnt := Nat.cast_le (α := ℝ) |>.mpr (split_last L i z tree)
    rw [Nat.cast_add,Nat.cast_sum] at cnt
    apply (cnt.trans (add_le_add (sum_le_sum left) right)).trans_eq
    have size : (T.card : ℝ) + 1 = q := by
      have h := tree.size
      rw [card_univ] at h
      unfold q
      exact_mod_cast h
    rw [sum_const,nsmul_eq_mul,card_insert_of_notMem out,pow_succ,pr_insert out]
    change (T.card : ℝ) * f + g = q^U.card*q*((1-1/q)*pr U (1/q) P +
      1/q*pr U (1/q) (fun S => P (insert i S)))
    rw [show (T.card : ℝ) = q-1 by linarith]
    unfold f g
    field_simp

/-- Appendix D. The independent markings have parameter 1/p, even when
the connected graph is far from complete. -/
theorem sauer (conn : Connected E) (p : 2 ≤ Fintype.card α) (L : Finset (ι → α)) :
    (L.card : ℝ) ≤ (Fintype.card α : ℝ)^Fintype.card ι *
      pr univ (1 / Fintype.card α) (Cert E univ L) := by
  have ne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,tree⟩ := spanning conn
  have h : Fixed univ (Classical.arbitrary α) L := by simp [Fixed]
  simpa only [card_univ] using section_weight tree p h

end
end Designs.Words
