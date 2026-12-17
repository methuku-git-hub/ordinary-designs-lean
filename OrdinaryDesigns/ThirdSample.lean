module

public import OrdinaryDesigns.MenuSelection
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

open Reserve Residual Balance Link Extension Fourier Filter Trimming
variable {D C κ p h J : ℕ} {G A : Family n t} {F Y : Family n k}
  {tiles : Finset (Family n t)} {α c C₀ β ξ : ℝ}

/-- Conditions on the pruned tiles before reserving any of their rows.
The first parameter D controls the exceptional families only. -/
def Pruned (D J h : ℕ) (α β c ξ C₀ : ℝ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) :=
  SeparateTiles tiles ∧ Shape h tiles ∧ (∀ T ∈ tiles, T ⊆ A) ∧
  (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) ∧ StableChecks k tiles A α ξ C₀ ∧
  (∃ d : ℝ, β*B n k t ≤ d ∧ Before (modulus k) tiles A F c d) ∧
  ∃ Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    ∀ e ∈ G, Live M e.val → e ∉ Z → Many J A F e

/-- Third sample. The constants c and C₀ must be fixed before h. The
extension constant C is fixed before the deletion tolerance ξ, which
can be arbitrarily small, and before the list and error parameters. -/
theorem third_sample (ht : t < k) (tp : 1 ≤ t)
    (cp : 0 < c) (cs : c ≤ 1) (bp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 →
    ∀ α β : ℝ, 0 < α → 0 < β → ∀ J : ℕ, 1 ≤ J →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ ξ₀ : ℝ, 0 < ξ₀ ∧
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∀ κ p, 1 ≤ κ → ∀ᶠ n : ℕ in atTop,
      ∀ (D : ℕ) (G : Family n t) (F : Family n k)
        (tiles : Finset (Family n t)) (A : Family n t),
      Pruned D J h α β c ξ C₀ G F tiles A → Ready D C κ p G F tiles A := by
  filter_upwards [menu_selection ht (modulus k) cp cs,
    ready_of_dense ht tp (half_pos cp) (by linarith) bp] with h pick sample
  intro adm α β ap vp J jp
  obtain ⟨C,pos,select⟩ := pick β vp J jp
  have fp : 0 < (toll k C:ℝ) := Nat.cast_pos.mpr (toll_pos k pos)
  refine ⟨2*C,by omega,1/(toll k C:ℝ),by positivity,?_⟩
  intro ξ xp price κ p kp
  filter_upwards [select,sample adm α β ξ ap vp xp κ p kp] with n choose finish
  rintro D G F tiles A ⟨sep,sh,sub,cover,stable,⟨d,size,dense⟩,Z,M,low,few,menus⟩
  obtain ⟨P,v,ok,K,free,test⟩ := choose tiles A F d sep sh sub cover size dense
  exact finish D C ((le_div_iff₀' fp).mp price) G F tiles A
    ⟨sep,sh,sub,cover,stable,P,v,Z,M,low,few,
      fun e i j m => ok e (menus e i j m),K,free,d,size,test⟩

end
end Designs.Trials
