module

public import OrdinaryDesigns.SpanningTests
public import OrdinaryDesigns.WeightedLemma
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

omit [NeZero M] in
theorem detects_add (a : apart tiles Q (supp f) (supp g)) :
    (detects Q (f+g)).card = (detects Q f).card + (detects Q g).card := by
  have eq : detects Q (f+g) = detects Q f ∪ detects Q g := by
    ext T
    by_cases h : T ∈ Q
    · rcases a.2.2 T h with e|e <;> simp [detects,pair_add,h,zero_pair e]
    simp [detects,h]
  rw [eq]
  apply card_union_of_disjoint
  intro V s t T h
  have i := mem_filter.mp (s h)
  have j := mem_filter.mp (t h)
  exact False.elim ((a.2.2 T i.1).elim (fun e => i.2 (zero_pair e))
    (fun e => j.2 (zero_pair e)))

theorem detects_total (h : U ∈ clusters M tiles A Q) :
    (detects Q (total U)).card = ∑ f ∈ U, (detects Q f).card := by
  induction U using Finset.induction_on with
  | empty => simp [detects,pair]
  | @insert f U no ih =>
    rw [show total (insert f U) = f+total U from sum_insert no,
      detects_add (sep_insert h no),sum_insert no,ih (cluster_down h (subset_insert _ _))]

def tests (K : Family n k) (X : Finset (Tag n t k M)) := detects K (total X.toLeft)

def fails (K : Family n k) (γ : ℝ) (X : Finset (Tag n t k M)) (Q : Family n k) : Prop :=
  X.toRight ⊆ Q ∧ ((tests K X ∩ Q).card : ℝ) < γ * wt (total X.toLeft)

theorem detect_of_avoid (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (q : Q ⊆ K)
    (good : Local.avoid (fails K γ) (records M tiles A K) Q) :
    Detect M tiles A Q γ := by
  intro f a
  obtain ⟨U,h,rfl⟩ := split_rep sep Q a
  rw [weight_total h,detects_total h,Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g m
  obtain ⟨X,r,b,eq⟩ := record_exists sep sub cover q (member h m).1 (member h m).2
  rw [← eq]
  have ee : tests K X ∩ Q = detects Q (total X.toLeft) := by
    ext T
    simp only [tests,detects,mem_inter,mem_filter]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨q p.1,p.2⟩,p.1⟩⟩
  rw [← ee]
  exact le_of_not_gt fun less => good X r ⟨b,less⟩

omit [NeZero M] in
theorem detects_mono (h : Q ⊆ K) (f : Word n t M) : detects Q f ⊆ detects K f :=
  filter_subset_filter _ h

omit [NeZero M] in
theorem fails_poles (K : Family n k) (γ : ℝ) (X : Finset (Tag n t k M)) :
    Lopsided.Poles (fails K γ X) X.toRight (tests K X) := by
  constructor
  · intro a no Q h
    refine ⟨fun x m => (mem_insert.mp (h.1 m)).resolve_left (fun eq => no (eq ▸ m)),?_⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr
      (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _)))) h.2
  intro a no Q h
  have eq : tests K X ∩ insert a Q = tests K X ∩ Q := by
    ext x
    by_cases e : x = a <;> simp [e,no]
  exact ⟨h.1.trans (subset_insert _ _),by rw [eq]; exact h.2⟩

end
end Designs.Fourier
