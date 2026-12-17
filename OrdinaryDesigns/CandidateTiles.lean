module

public import OrdinaryDesigns.ThinTests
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

/-- A test family may have arbitrarily large maximum degree. Its
detection coefficient need only grow proportionally to that degree. -/
def Candidates (D C h : ℕ) (α c C₀ : ℝ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) (Y : Family n k) :=
  ∃ V ⊆ A, ∃ kept : Finset (Family n t),
    (∀ T ∈ tiles, T ∉ kept → Disjoint V T) ∧ SeparateTiles kept ∧ Shape h kept ∧
    (∀ T ∈ kept, T ⊆ V) ∧ (∀ e ∈ V, ∃ T ∈ kept, e ∈ T) ∧
    (∃ L : ℝ, 0 < L ∧ Sparse (modulus k) k kept V α L ∧ Closed V α L C₀) ∧
    StarBound V α ∧
    ∃ P Z : Family n t, ∃ M : Finset (Finset (Fin n)),
      SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
      (∀ e ∈ G \ V, Live M e.val → e ∉ Z → Many C P F e) ∧
      ∃ K ⊆ Y, P ⊆ V ∧ Disjoint P (covered t K) ∧ K ⊆ legal V F ∧
        ∃ d : ℝ, 1 ≤ d ∧ (delta t K : ℝ) ≤ d ∧ Detect (modulus k) kept V K (c*d)

theorem ready_of_candidates (ht : t < k) (tp : 1 ≤ t)
    {c C₀ : ℝ} (cp : 0 < c) (bp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 →
      ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
      ∀ D C κ p, ∀ (G : Family n t) (F : Family n k)
        (tiles : Finset (Family n t)) (A : Family n t),
      Reliable t κ p (Candidates D C h α c C₀ G F tiles A) → Ready D C κ p G F tiles A := by
  obtain ⟨γ,gp,pack⟩ := detecting_packing ht tp (modulus k) cp
  filter_upwards [ready_of_tested ht tp gp bp,pack] with h test pick
  intro adm α ap
  filter_upwards [test adm α ap] with n ready
  intro D C κ p G F tiles A ok
  apply ready D C κ p G F tiles A
  refine ok.mono ?_
  rintro Y ⟨V,v,kept,discard,sep,sh,inc,cover,localData,count,
    P,Z,M,small,few,menus,K,m,pv,dj,leg,d,dp,deg,det⟩
  obtain ⟨Q,q,good,detect⟩ := pick kept V K d sep sh inc cover dp deg det
  exact ⟨V,v,kept,discard,sep,sh,inc,cover,localData,count,
    P,Z,M,small,few,menus,Q,q.trans m,pv,dj.mono_right (Thin.cover_le q),q.trans leg,good,detect⟩

end
end Designs.Trials
