module

public import OrdinaryDesigns.ProtectedMatching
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

theorem to_sum {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ a ∈ S, if p a then 1 else 0 := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

theorem average {α β : Type} [Fintype β] {T : Finset α} (ne : T.Nonempty)
    (P : α → β → Prop) {q : ℕ}
    (rare : ∀ a ∈ T, q*3*(univ.filter fun b => ¬ P a b).card ≤ Fintype.card β) :
    q*(univ.filter fun b => ¬2*T.card ≤ 3*(T.filter fun a => P a b).card).card ≤
      Fintype.card β := by
  let B := univ.filter fun b => ¬2*T.card ≤ 3*(T.filter fun a => P a b).card
  let bad := fun b => (T.filter fun a => ¬P a b).card
  have one (b : β) (hb : b ∈ B) : T.card ≤ 3*bad b := by
    have h := (mem_filter.mp hb).2
    have count : (T.filter fun a => P a b).card + bad b = T.card := by
      unfold bad
      rw [to_sum,to_sum,← sum_add_distrib]
      have eq (a : α) (_ : a ∈ T) :
          (if P a b then (1:ℕ) else 0) + (if ¬P a b then 1 else 0) = 1 := by
        by_cases p : P a b <;> simp [p]
      simp only [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    omega
  have both : (∑ b, bad b) = ∑ a ∈ T, (univ.filter fun b => ¬P a b).card := by
    simp only [bad,to_sum]
    rw [sum_comm]
  have le := (sum_le_sum one).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum,both] at le
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  rw [Nat.mul_left_comm,Nat.mul_comm T.card]
  apply (Nat.mul_le_mul_left q le).trans
  rw [← Nat.mul_assoc,mul_sum]
  exact (sum_le_sum rare).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])

theorem filter_same {α : Type} {T : Finset α} {p : α → Prop} {a b : DecidablePred p} :
    @Finset.filter α p a T ⊆ @Finset.filter α p b T := by
  rw [Subsingleton.elim a b]

theorem many_inputs {α : Type} {T : Finset α} (ne : T.Nonempty) (hn : 3 ≤ n)
    (P : α → Family n k → Prop) (rare : ∀ a ∈ T, Reliable t κ (M+1) (P a)) :
    Reliable t κ M (fun X => 2*T.card ≤ 3*(T.filter fun a => P a X).card) := by
  intro m size
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (average (q := n^M) ne (fun a (x : Lists n k t m) => P a (seen x)) ?_)
  · exact filter_same
  intro a ha
  have h := rare a ha m size
  rw [pow_succ] at h
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (card_le_card ?_)).trans h
  exact fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

end
end Designs.Protect
