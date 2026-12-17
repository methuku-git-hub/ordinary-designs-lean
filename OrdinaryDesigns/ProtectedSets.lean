module

public import OrdinaryDesigns.Decomposition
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

/-- Fix r rows uniformly without replacement. -/
theorem ratio {v s : ℕ} (hs : s ≤ r) (hk : 1 ≤ K) (small : K*r ≤ v) :
    K^s * (v-s).choose (r-s) ≤ v.choose r := by
  induction s generalizing r v with
  | zero => simp
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.mul_succ] at small
      cases v with
      | zero => omega
      | succ v =>
        have h := ih (r := r) (v := v) (by omega) (by omega)
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,pow_succ',Nat.mul_assoc]
        apply (Nat.mul_le_mul_left K h).trans
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
        rw [← Nat.add_one_mul_choose_eq,mul_right_comm]
        exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; omega)

theorem held (hk : 1 ≤ K) (small : K*r ≤ G.card) (R : Family n t) :
    K^R.card * ((G.powersetCard r).filter fun A => R ⊆ A).card ≤
      (G.powersetCard r).card := by
  let S := (G.powersetCard r).filter fun A => R ⊆ A
  by_cases ne : S.Nonempty
  · obtain ⟨A,hA⟩ := ne
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    obtain ⟨ag,ar⟩ := mem_powersetCard.mp hA
    have hs := (card_le_card ha).trans_eq ar
    have counts : S.card ≤ ((G \ R).powersetCard (r-R.card)).card := by
      apply card_le_card_of_injOn (fun A => A \ R)
      · intro B hb
        obtain ⟨p,q⟩ := mem_filter.mp hb
        obtain ⟨j,b⟩ := mem_powersetCard.mp p
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff j (Subset.refl _),
          by rw [card_sdiff_of_subset q,b]⟩
      intro B hB C hC eq
      dsimp only at eq
      rw [← sdiff_union_of_subset (mem_filter.mp hB).2,
        ← sdiff_union_of_subset (mem_filter.mp hC).2,eq]
    apply (Nat.mul_le_mul_left _ counts).trans
    rw [card_powersetCard,card_sdiff_of_subset (ha.trans ag),card_powersetCard]
    exact ratio hs hk small
  change _ * S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.mul_zero]
  exact Nat.zero_le _

theorem average_cost {S : Finset (Family n t)} (hk : 1 ≤ K) (small : K*r ≤ G.card)
    (sub : S ⊆ G.powersetCard r) (R : Family n t) :
    ∑ A ∈ S, K^(R ∩ A).card ≤ 2^R.card * (G.powersetCard r).card := by
  let f (B A : Family n t) := if B ⊆ A then K^B.card else 0
  have one (A : Family n t) (_h : A ∈ S) :
      K^(R ∩ A).card ≤ ∑ B ∈ R.powerset, f B A := by
    apply le_trans _ (single_le_sum (f := fun B => f B A)
      (fun _ _ => Nat.zero_le _) (mem_powerset.mpr (show R ∩ A ⊆ R from inter_subset_left)))
    unfold f
    rw [ite_eq_left inter_subset_right]
  apply (sum_le_sum one).trans
  rw [sum_comm,← card_powerset,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun B _ => ?_
  apply le_trans _ (held hk small B)
  unfold f
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))

end
end Designs.Protect
