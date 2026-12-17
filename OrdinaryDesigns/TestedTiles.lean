module

public import OrdinaryDesigns.TrialFinish
public import OrdinaryDesigns.SubsetTheorem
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

open Reserve Residual Balance Link Extension Fourier Filter
variable {D C κ p h : ℕ} {G A : Family n t} {F Y : Family n k}
  {tiles : Finset (Family n t)}

/-- The output needed from the third list sample. The detection
coefficient γ and closure constant C₀ must be fixed before h. -/
def Tested (D C h : ℕ) (α γ C₀ : ℝ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) (Y : Family n k) :=
  ∃ V ⊆ A, ∃ kept : Finset (Family n t),
    (∀ T ∈ tiles, T ∉ kept → Disjoint V T) ∧ SeparateTiles kept ∧ Shape h kept ∧
    (∀ T ∈ kept, T ⊆ V) ∧ (∀ e ∈ V, ∃ T ∈ kept, e ∈ T) ∧
    (∃ L : ℝ, 0 < L ∧ Sparse (modulus k) k kept V α L ∧ Closed V α L C₀) ∧
    StarBound V α ∧
    ∃ P Z : Family n t, ∃ M : Finset (Finset (Fin n)),
      SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
      (∀ e ∈ G \ V, Live M e.val → e ∉ Z → Many C P F e) ∧
      ∃ Q ⊆ Y, P ⊆ V ∧ Disjoint P (covered t Q) ∧
        Q ⊆ legal V F ∧ IsPacking t Q ∧ Detect (modulus k) kept V Q γ

theorem ready_of_tested (ht : t < k) (tp : 1 ≤ t)
    {γ C₀ : ℝ} (gp : 0 < γ) (cp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 →
      ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
      ∀ D C κ p, ∀ (G : Family n t) (F : Family n k)
        (tiles : Finset (Family n t)) (A : Family n t),
      Reliable t κ p (Tested D C h α γ C₀ G F tiles A) → Ready D C κ p G F tiles A := by
  filter_upwards [subset_theorem ht tp (base ht.le) gp cp] with h test
  intro adm α ap
  filter_upwards [test α ap] with n adjust
  intro D C κ p G F tiles A ok
  refine ok.mono ?_
  rintro Y ⟨V,v,kept,discard,sep,sh,inc,cover,⟨L,pos,short,close⟩,count,
    P,Z,M,small,few,menus,Q,m,pv,dj,leg,pack,det⟩
  refine ⟨V,v,kept,discard,?_,P,Z,M,small,few,menus,Q,m,pv,dj,leg,pack,
    adjust V kept Q sep sh inc cover pack L pos short close count det⟩
  intro T hs
  rw [inter_eq_right.mpr (inc _ hs)]
  obtain ⟨H,e,rfl⟩ := sh _ hs
  exact Signed.tile_div (by rwa [e])

end
end Designs.Trials
