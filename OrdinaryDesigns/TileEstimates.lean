module

public import OrdinaryDesigns.BannedTiles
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
variable {D C h E : ℕ} {G A : Family n t} {F : Family n k}
  {tiles : Finset (Family n t)} {α c C₀ β ξ x : ℝ}

/-- Properties of the union of marked tiles after pruning. These
use the complete host and are checked only at the initial union. -/
def Estimates (k D J h : ℕ) (α β c C₀ : ℝ)
    (tiles : Finset (Family n t)) (A : Family n t) :=
  SeparateTiles tiles ∧ Shape h tiles ∧ (∀ T ∈ tiles, T ⊆ A) ∧
  (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) ∧ StarBound A α ∧
  (∃ L : ℝ, 0 < L ∧ Sparse (modulus k) k tiles A α L ∧ Closed A α (3*L) C₀) ∧
  (∃ x : ℝ, β*B n k t ≤ x ∧ Before (modulus k) tiles A (∅ : Family n k) c x) ∧
  ∃ Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    ∀ e : Face n t, Live M e.val → e ∉ Z → Many (k := k) J A ∅ e

theorem Estimates.prune (ht : t < k) (hn : 2*k ≤ n)
    (cp : 0 < c) (bp : 0 < β) (xp : 0 < ξ)
    (small : 2*2^k*(2*k:ℝ)*ξ ≤ c/2*β)
    (price : (delta t F:ℝ) ≤ c/2*β*B n k t) (few : 2*J*delta t F ≤ B n k t)
    (a : Estimates k D J h α β c C₀ tiles A) :
    Pruned D (2*J) h α β (c/2) ξ C₀ G F tiles A := by
  obtain ⟨sep,sh,sub,cov,star,⟨L,lp,short,cl⟩,⟨x,b,raw⟩,Z,M,s,many,ext⟩ := a
  have safe := ban_tests (F := F) raw (price.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (by positivity)))
  exact ⟨sep,sh,sub,cov,stable_detection ht hn xp (half_pos cp) bp small b safe.detect lp
    short cl star,⟨x,b,safe⟩,Z,M,s,many,fun e _ r z => ban_extensions (ext _ r z) few⟩

theorem ready_of_estimates (ht : t < k) (tp : 1 ≤ t)
    (cp : 0 < c) (cs : c ≤ 1) (bp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 →
    ∀ α β : ℝ, 0 < α → 0 < β → ∀ J : ℕ, 1 ≤ J →
    ∃ C E : ℕ, 1 ≤ C ∧ 1 ≤ E ∧ ∀ κ p, 1 ≤ κ → ∀ᶠ n : ℕ in atTop,
      ∀ (D : ℕ) (G : Family n t) (F : Family n k), E * delta t F ≤ B n k t →
        ∀ (tiles : Finset (Family n t)) (A : Family n t),
          Estimates k D J h α β c C₀ tiles A → Ready D C κ p G F tiles A := by
  filter_upwards [third_sample ht tp (half_pos cp) (by linarith) bp] with h get
  intro adm α β ap vp J jp
  obtain ⟨C,pos,ξ₀,hp,a⟩ := get adm α β ap vp (2*J) (by omega)
  obtain ⟨E,e⟩ := exists_nat_gt (1/(c/2*β))
  let u := (2*2^k*(2*k:ℝ))
  have up : 0 < u := by
    have : 0 < k := by omega
    unfold u
    positivity
  let ξ := min ξ₀ (c/2*β/u)
  have xp : 0 < ξ := by unfold ξ; positivity
  have s : u*ξ ≤ c/2*β := (le_div_iff₀' up).mp (min_le_right _ _)
  refine ⟨C,max (2*J) E,pos,by omega,?_⟩
  intro κ p kp
  filter_upwards [a ξ xp (min_le_left _ _) κ p kp,eventually_ge_atTop (2*k)] with n use hn
  intro D G F few tiles A raw
  have b := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans few
  have l : (E:ℝ)*delta t F ≤ B n k t := by exact_mod_cast b
  have cost : (delta t F:ℝ) ≤ c/2*β*B n k t := by
    have le := (div_lt_iff₀' (by positivity : 0 < c/2*β)).mp e
    calc
      _ ≤ c/2*β*E*delta t F := by
        simpa using mul_le_mul_of_nonneg_right le.le (Nat.cast_nonneg (delta t F) : (0:ℝ) ≤ _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left l (by positivity)
  exact use _ _ _ _ _ (raw.prune ht hn cp vp xp s cost
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans few))

end
end Designs.Trials
