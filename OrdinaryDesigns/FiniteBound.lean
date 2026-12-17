module

public import OrdinaryDesigns.Vacancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped Classical BigOperators
noncomputable section

variable {n k t h d C l m J K u : ℕ} {F : Family n k} {θ : ℝ}

theorem split_bad {α : Type} [Fintype α] [Nonempty α] {P Q R : α → Prop} {p q : ℝ}
    (imp : ∀ x, P x → Q x → R x)
    (a : chance (fun x => ¬ P x) ≤ p) (b : chance (fun x => ¬ Q x) ≤ q) :
    chance (fun x => ¬ R x) ≤ p + q := by
  apply le_trans _ (add_le_add a b)
  simp only [chance,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hp : P x
  · rw [bit_no (not_not.mpr hp),zero_add]
    exact bit_mono fun no hq => no (imp x hp hq)
  rw [bit_yes hp]
  exact le_trans (by unfold bit; split <;> simp : bit (¬R x) ≤ 1)
    (le_add_of_nonneg_right (bit_pos _))

theorem endpoint_bound (hk : t < k) (hn : k ≤ n) (ld : l ≤ d) (ht : 0 ≤ θ)
    (small : rate n k t ≤ 1/2) (pos : 0 < quota h m C)
    (upper : 4*b k t*(delta t F + h) ≤ B n k t) :
    chance (fun x : Word n k t d => let E := exceptional l h m C x
      ¬ Ends h l d E (trace E F (history x))) ≤
      emptyCost n k t l + N n t * finishCost n k t h d θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  have right : chance (fun x : Word n k t d => ¬ MinDegree t h (through F (history x) d)) ≤
      N n t * finishCost n k t h d θ := by
    apply all_rows (P := fun e x => degree (through F (history x) d) e.val < h)
    · intro x hx
      unfold MinDegree at hx
      push Not at hx
      exact hx
    exact fun e => upper_tail hk hn ht upper e d
  refine split_bad (R := fun x => Ends h l d (exceptional l h m C x)
    (trace (exceptional l h m C x) F (history x))) ?_ (vacant hk hn ld small) right
  rintro x ⟨e,miss⟩ full
  exact ⟨⟨e,vacant_left miss F h m C pos⟩,fun f hf => by rw [trace_degree hf]; exact full f⟩

def totalCost (n k t h m C l d J K : ℕ) (θ : ℝ) :=
  (emptyCost n k t l + N n t * finishCost n k t h d θ) +
  (commonCost n k t C d + (crowdCost n k t h m C l d θ +
    (lowPairCost n k t h m C l d θ + thinCost n k t h m C l d (scale k t J K h) θ)))

theorem bound (hk : t < k) (hn : k ≤ n) (ht : 1 ≤ t) (ld : l ≤ d) (pos : 0 ≤ θ)
    (small : rate n k t ≤ 1/2) (cq : 0 < quota h m C)
    (budget : 4*b k t*(delta t F + jointQuota k t h C m) ≤ B n k t)
    (sep : 4*b k t * Designs.d k t ≤ n-t) (big : 2*scale k t J K h*C ≤ n) :
    chance (fun x : Word n k t d => ¬ typical F l h m C J K x) ≤
      totalCost n k t h m C l d J K θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  have upper : 4*b k t*(delta t F + h) ≤ B n k t :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (show h ≤ jointQuota k t h C m by
      unfold jointQuota threshold; omega))).trans budget
  have combine {P Q : Word n k t d → Prop} {p q : ℝ}
      (a : chance (fun x => ¬ P x) ≤ p) (b : chance (fun x => ¬ Q x) ≤ q) :
      chance (fun x => ¬ (P x ∧ Q x)) ≤ p+q :=
    split_bad (R := fun x => P x ∧ Q x) (fun _ => And.intro) a b
  exact combine (endpoint_bound hk hn ld pos small cq upper)
    (combine (common_draws hk hn d C)
      (combine (crowding hk.le hn ld pos h m C)
        (combine (isolation hk hn ld pos budget sep) (thin_estimate hk.le hn ht ld pos big m))))

theorem to_counts {α : Type} [Fintype α] [Nonempty α] {r : ℝ} (P : α → Prop)
    [DecidablePred P] (p : chance P ≤ r) (small : (2*u : ℝ) * r ≤ 1) :
    2*u * (univ.filter P).card ≤ Fintype.card α := by
  have size : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have le := (mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 2*u)).trans small
  rw [chance_card,← mul_div_assoc, div_le_iff₀ size,one_mul] at le
  exact_mod_cast le

end
end Designs.Draw
