module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section
namespace Designs.Branch
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] {S : Finset (Finset α)} {r : ℕ}
  {M : Finset α → Finset α} {P : α → Prop}

/-- Uniform measure on the leaves, with r choices at each step. -/
def Spread (r : ℕ) (S : Finset (Finset α)) :=
  ∀ T : Finset α, r^T.card * (S.filter fun Q => T ⊆ Q).card ≤ S.card

def step (S : Finset (Finset α)) (M : Finset α → Finset α) :=
  S.biUnion fun Q => (M Q).image (fun B => insert B Q)

structure Fresh (S : Finset (Finset α)) (M : Finset α → Finset α) (P : α → Prop) (r : ℕ) :
    Prop where
  old : ∀ Q ∈ S, ∀ B ∈ Q, ¬P B
  new : ∀ Q ∈ S, ∀ B ∈ M Q, P B
  size : ∀ Q ∈ S, (M Q).card = r

theorem mem_step {U : Finset α} :
    U ∈ step S M ↔ ∃ Q ∈ S, ∃ B ∈ M Q, insert B Q = U := by
  simp only [step,mem_biUnion,mem_image]

theorem Fresh.size_step (ok : Fresh S M P r) : (step S M).card = S.card*r := by
  have undo (Q) (hq : Q ∈ S) (B) (hb : B ∈ M Q) :
      (insert B Q).filter (fun T => ¬P T) = Q := by
    rw [filter_insert,ite_eq_right (not_not.mpr (ok.new Q hq B hb)),
      filter_eq_self.mpr (ok.old Q hq)]
  unfold step
  rw [card_biUnion]
  · apply sum_const_nat
    intro Q hq
    rw [card_image_of_injOn,ok.size Q hq]
    intro B hb C hc eq
    change insert B Q = insert C Q at eq
    have h : B ∈ insert C Q := eq ▸ mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (fun hh => ok.old Q hq B hh (ok.new Q hq B hb))
  intro Q hq R hr ne
  apply disjoint_left.mpr
  intro U hu hv
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨C,hc,eq⟩ := mem_image.mp hv
  exact ne ((undo Q hq B hb).symm.trans (eq ▸ undo R hr C hc))

theorem first : Spread r ({∅} : Finset (Finset α)) := by
  intro T
  by_cases h : T = ∅
  · simp [h]
  simp [filter_singleton,h]

theorem Fresh.advance (ok : Fresh S M P r) (prev : Spread r S) :
    Spread r (step S M) := by
  intro T
  rw [ok.size_step]
  by_cases h : ∃ B ∈ T, P B
  · obtain ⟨B,hb,p⟩ := h
    have bound : ((step S M).filter fun U => T ⊆ U).card ≤
        (S.filter fun Q => T.erase B ⊆ Q).card := by
      apply card_le_card_of_injOn (fun U => U.erase B)
      · intro U hU
        obtain ⟨s,sub⟩ := mem_filter.mp hU
        obtain ⟨Q,hq,C,hc,rfl⟩ := mem_step.mp s
        have eq := (mem_insert.mp (sub hb)).resolve_right (fun b => ok.old Q hq B b p)
        subst C
        dsimp only
        rw [erase_insert (fun b => ok.old Q hq B b p)]
        refine mem_filter.mpr ⟨hq,?_⟩
        intro V hv
        exact (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
      intro U hU V hV eq
      change U.erase B = V.erase B at eq
      rw [← insert_erase ((mem_filter.mp hU).2 hb),eq,insert_erase ((mem_filter.mp hV).2 hb)]
    have power : T.card = (T.erase B).card + 1 := (card_erase_add_one hb).symm
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [power,pow_succ,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (prev _)
  let R := S.filter fun Q => T ⊆ Q
  have inc : ((step S M).filter fun U => T ⊆ U) ⊆ step R M := by
    intro U hU
    obtain ⟨s,sub⟩ := mem_filter.mp hU
    obtain ⟨Q,hq,C,hc,rfl⟩ := mem_step.mp s
    refine mem_step.mpr ⟨Q,mem_filter.mpr ⟨hq,?_⟩,C,hc,rfl⟩
    intro B hb
    exact (mem_insert.mp (sub hb)).resolve_left fun eq => h ⟨B,hb,eq.symm ▸ ok.new Q hq C hc⟩
  have rest : Fresh R M P r :=
    ⟨fun Q hq => ok.old Q (mem_filter.mp hq).1,fun Q hq => ok.new Q (mem_filter.mp hq).1,
      fun Q hq => ok.size Q (mem_filter.mp hq).1⟩
  apply (Nat.mul_le_mul_left _ (card_le_card inc)).trans
  rw [rest.size_step,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (prev _)

end
end Designs.Branch
