module

public import OrdinaryDesigns.MarkedTile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

variable {P : Family n t} {L s : ℕ}

omit [NeZero M] in
theorem short_detection (co : Draw.Codegrees L t Q) (short : wt f ≤ s)
    (safe : wt f ≤ 2*(supp f \ P).card) (gp : 0 ≤ γ)
    (deg : ∀ e ∈ supp f \ P, 2*γ + s*L ≤ degree Q e.val) :
    γ*wt f ≤ (detects Q f).card := by
  have bound (e) (m : e ∈ supp f \ P) : 2*γ ≤ (exclusive Q (supp f) e).card := by
    have c := (exclusive_size co (supp f) e).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right L short) _)
    have d : (degree Q e.val:ℝ) ≤ (exclusive Q (supp f) e).card + (s:ℝ)*L := by exact_mod_cast c
    linarith [deg e m]
  have u : (supp f \ P).biUnion (exclusive Q (supp f)) ⊆ detects Q f := by
    intro T m
    obtain ⟨e,u,j⟩ := mem_biUnion.mp m
    exact detects_exclusive (mem_sdiff.mp u).1 j
  have d : Set.PairwiseDisjoint (↑(supp f \ P) : Set (Face n t)) (exclusive Q (supp f)) := by
    intro e _ g m ne
    exact disjoint_left.mpr fun T i j => (mem_filter.mp i).2 g (mem_sdiff.mp m).1 ne.symm
      (mem_filter.mp (mem_filter.mp j).1).2
  have le := card_le_card u
  rw [card_biUnion d] at le
  apply le_trans _ (Nat.cast_le.mpr le)
  rw [Nat.cast_sum]
  apply le_trans _ (sum_le_sum bound)
  rw [sum_const,nsmul_eq_mul,show ((supp f \ P).card : ℝ)*(2*γ) =
    γ*(2*(supp f \ P).card) by ring]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast safe) gp

omit [NeZero M] in
theorem lost_tests (loss : ∀ e ∈ supp f, degree (K \ Q) e.val ≤ L) :
    (detects K f).card ≤ (detects Q f).card + wt f * L := by
  have sub : detects K f ⊆ detects Q f ∪ (supp f).biUnion (Draw.star (K \ Q)) := by
    intro T m
    obtain ⟨u,v⟩ := mem_filter.mp m
    by_cases h : T ∈ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨h,v⟩)
    obtain ⟨e,j,b⟩ := not_disjoint_iff.mp
      (show ¬Disjoint (supp f) (covered t {T}) from fun d => v (zero_pair d))
    obtain ⟨B,i,x⟩ := Thin.cover_mem.mp b
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,j,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨u,h⟩,(mem_singleton.mp i) ▸ x⟩⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans ((sum_le_sum loss).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul]; rfl))

omit [NeZero M] in
theorem long_detection (loss : ∀ e ∈ supp f, degree (K \ Q) e.val ≤ L)
    (scale : γ + L ≤ c) (high : c*wt f ≤ (detects K f).card) :
    γ*wt f ≤ (detects Q f).card := by
  have d : ((detects K f).card:ℝ) ≤ (detects Q f).card + (wt f:ℝ)*L := by
    exact_mod_cast lost_tests loss
  linarith [mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (wt f) : (0:ℝ) ≤ _)]

theorem detects_subset (a : U ∈ clusters M tiles A K) (q : Q ⊆ K) :
    (detects Q (total U)).card = ∑ f ∈ U, (detects Q f).card := by
  induction U using Finset.induction_on with
  | empty => simp [detects,pair]
  | @insert f U no ih =>
    have h := sep_insert a no
    have d : apart tiles Q (supp f) (supp (total U)) :=
      ⟨h.1,h.2.1,fun T m => h.2.2 _ (q m)⟩
    rw [show total (insert f U) = f+total U from sum_insert no,
      detects_add d,sum_insert no,ih (cluster_down a (subset_insert _ _))]

end
end Designs.Fourier
