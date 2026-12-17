module

public import OrdinaryDesigns.PeelTile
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

variable {δ l : ℝ}

def activity (l : ℝ) (f : Word n t M) := 2*exp (-(l*wt f))

omit [NeZero M] in
theorem act_pos (l : ℝ) (f : Word n t M) : 0 ≤ activity l f := by
  unfold activity
  positivity

theorem weight_total (h : U ∈ clusters M tiles A Q) :
    wt (total U) = ∑ f ∈ U, wt f := by
  induction U using Finset.induction_on with
  | empty => simp [wt,supp]
  | @insert f U no ih =>
    rw [show total (insert f U) = f+total U from sum_insert no,
      weight_add (sep_insert h no).1,sum_insert no,ih (cluster_down h (subset_insert _ _))]

theorem act_prod (l : ℝ) (h : U ∈ clusters M tiles A Q) :
    ∏ f ∈ U, activity l f = 2^U.card * exp (-(l*wt (total U))) := by
  simp only [activity,prod_mul_distrib,prod_const,← exp_sum,sum_neg_distrib,
    ← mul_sum,weight_total h,Nat.cast_sum]

theorem act_split (l : ℝ) (h : U ∈ clusters M tiles A Q)
    (d : Disjoint (supp g) (supp (total U))) :
    activity l (g + total U) ≤ activity l g * ∏ f ∈ U, activity l f := by
  rw [act_prod l h,activity,activity,weight_add d,Nat.cast_add,mul_add,neg_add,exp_add,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

def LocalMass (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (Q : Family n k)
    (l δ : ℝ) := ∀ T ∈ tiles,
  (∑ f ∈ localWords M k T, activity l f) * exp ((hood tiles Q T).card * δ) ≤ δ

def RootMass (M : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t)
    (Q : Family n k) (l δ : ℝ) := ∀ e, ∑ f ∈ (model M tiles A Q).parts
      with e ∈ supp f, activity l f ≤ δ

/-- Sum connected components without enumerating their spanning trees.
After removing one tile, every remaining component touches its neighbourhood. -/
theorem root_bound (sep : SeparateTiles tiles) (sub : ∀ T ∈ tiles, T ⊆ A)
    (cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) (dp : 0 ≤ δ)
    (loc : LocalMass M k tiles Q l δ) : RootMass M tiles A Q l δ := by
  let D := model M tiles A Q
  let P (r : ℕ) := D.parts.filter fun f => wt f < r
  have bound (r : ℕ) (e : Face n t) : ∑ f ∈ P r with e ∈ supp f, activity l f ≤ δ := by
    induction r generalizing e with
    | zero => simpa [P] using dp
    | succ r ih =>
      by_cases h : e ∈ A
      · obtain ⟨T,m,hit⟩ := cover e h
        let B := atRoots (P r) supp (hood tiles Q T)
        let X := localWords M k T ×ˢ B.powerset
        let w (z : Word n t M × Finset (Word n t M)) :=
          activity l z.1 * ∏ g ∈ z.2, activity l g
        have enc (f) (hf : f ∈ (P (r+1)).filter fun f => e ∈ supp f) :
            ∃ z ∈ X, z.1 + total z.2 = f ∧ activity l f ≤ w z := by
          obtain ⟨hf,i⟩ := mem_filter.mp hf
          obtain ⟨a,b⟩ := mem_filter.mp hf
          obtain ⟨U,u,eq,v,d,c⟩ := peel sep (sub _ m) m a (fun z => disjoint_left.mp z i hit)
          have inc : U ⊆ B := by
            intro g hg
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Model.mem.mp u).1 hg,
              (c g hg).1.trans_le (Nat.le_of_lt_succ b)⟩,(c g hg).2⟩
          refine ⟨(cut f T,U),mem_product.mpr ⟨v,mem_powerset.mpr inc⟩,eq.symm,?_⟩
          exact (congrArg (activity l) eq).le.trans (act_split l u d)
        have pos (x) (_ : x ∈ X) : 0 ≤ w x :=
          mul_nonneg (act_pos _ _) (prod_nonneg fun _ _ => act_pos _ _)
        apply (mass_bound pos (fun z => z.1 + total z.2) enc).trans
        unfold X w
        rw [sum_product]
        simp only [← mul_sum,← sum_mul]
        apply le_trans _ (loc T m)
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => act_pos _ _)
        exact rooted (act_pos _) ih _
      have z : (P (r+1)).filter (fun f => e ∈ supp f) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro f hf
        obtain ⟨m,i⟩ := mem_filter.mp hf
        exact h (rep_support (mem_filter.mp (mem_filter.mp m).1).1 i)
      rwa [z,sum_empty]
  intro e
  have eq : P (A.card+1) = D.parts := filter_eq_self.mpr fun f hf =>
    Nat.lt_succ_of_le (card_le_card (rep_support (mem_filter.mp hf).1))
  simpa only [eq] using bound (A.card+1) e

end
end Designs.Fourier
