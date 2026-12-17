module

public import OrdinaryDesigns.TrialSupports
public import OrdinaryDesigns.ReserveData
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Words Residual Reserve Extension Balance Link
variable {κ M D C : ℕ} {F X Y Q : Family n k} {G V A B : Family n t}
  {tiles : Finset (Family n t)}

/-- Section 12 together with the required consequence of the subset-sum
criterion. V is the row family remaining after discarding whole tiles. -/
def Selection (D C : ℕ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) (Y : Family n k) :=
  ∃ V ⊆ A, ∃ kept : Finset (Family n t),
    (∀ T ∈ tiles, T ∉ kept → Disjoint V T) ∧ Tilewise k kept V ∧
    ∃ P Z : Family n t, ∃ M : Finset (Finset (Fin n)),
      SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
      (∀ e ∈ G \ V, Live M e.val → e ∉ Z → Many C P F e) ∧
      ∃ Q ⊆ Y, P ⊆ V ∧ Disjoint P (covered t Q) ∧
        Q ⊆ legal V F ∧ IsPacking t Q ∧ Adjust kept V Q

def Ready (D C κ M : ℕ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) :=
  Reliable t κ M (Selection D C G F tiles A)

def FirstTwo (D C κ M : ℕ) (G : Family n t) (F X : Family n k) :=
  ∃ H ⊆ G, D * delta (t-1) H ≤ n ∧ Prepared H F (Ready D C κ M G F) X

theorem two_mono (s : X ⊆ Y) (a : FirstTwo D C κ M G F X) :
    FirstTwo D C κ M G F Y := by
  obtain ⟨H,h,b,p⟩ := a
  exact ⟨H,h,b,prepared_mono s p⟩

theorem finish (ht : t ≤ k) (a : FirstTwo D C κ M G F X) :
    Reliable t κ M (fun Y => Data D C G F (X ∪ Y)) := by
  obtain ⟨H,h,b,tiles,A,B,ready,inc,sub,dj,use⟩ := a
  unfold Ready at ready
  refine ready.mono ?_
  rintro Y ⟨V,s,kept,drop,all,P,Z,L,small,few,menus,Q,found,p,q,leg,pack,adjust⟩
  have univ := discard_tiles s drop use
  have bound : B ∪ V ⊆ H := union_subset sub (s.trans inc)
  have size : delta (t-1) (B ∪ V) ≤ delta (t-1) H := by
    apply Finset.sup_le
    exact fun e _ => (degree_mono bound e.val).trans (degree_le_delta _ _)
  have absorb := Reserve.assemble ht (dj.mono_right s) univ p q leg pack adjust
  refine ⟨B ∪ V,P,Z,L,bound.trans h,fill_div (univ _ (Subset.refl _) all),
    (Nat.mul_le_mul_left D size).trans b,
    absorbs_mono absorb (union_subset_union (Subset.refl _) found),small,few,?_⟩
  exact fun e he => menus _ (sdiff_subset_sdiff (Subset.refl _) subset_union_right he)

theorem combine (ht : t ≤ k) (mp : 1 ≤ M) (hn : 2^κ < n)
    (one : Reliable t (3*κ) (M*2) (FirstTwo D C (3*κ) (M*2) G F)) :
    Reliable t κ M (Data D C G F) :=
  Residual.bind hn one (fun _ h => finish ht h) (fun s => data_mono s) mp

end
end Designs.Trials
