module

public import OrdinaryDesigns.KeepExtensions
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
variable {D C κ p h : ℕ} {G A : Family n t} {F Y : Family n k}
  {tiles : Finset (Family n t)} {α c C₀ β ξ : ℝ}

def StableChecks (k : ℕ) (tiles : Finset (Family n t)) (A : Family n t)
    (α ξ C₀ : ℝ) :=
  StarBound A α ∧ ∀ S V, Retains tiles S A V → (delta (t-1) (A \ V):ℝ) ≤ ξ*n →
    ∃ L : ℝ, 0 < L ∧ Sparse (modulus k) k S V α L ∧ Closed V α L C₀

/-- Dense inputs for the third sample. Extension counts must include
roots that themselves lie on a tile that could later be discarded. -/
def DenseCandidates (D C h : ℕ) (α β c ξ C₀ : ℝ) (G : Family n t) (F : Family n k)
    (tiles : Finset (Family n t)) (A : Family n t) :=
  SeparateTiles tiles ∧ Shape h tiles ∧ (∀ T ∈ tiles, T ⊆ A) ∧
  (∀ e ∈ A, ∃ T ∈ tiles, e ∈ T) ∧ StableChecks k tiles A α ξ C₀ ∧
  ∃ P ⊆ A, ∃ Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    (∀ e ∈ G, Live M e.val → e ∉ Z → Many C P F e) ∧
    ∃ K : Family n k, Disjoint K F ∧ ∃ d : ℝ, β*B n k t ≤ d ∧
      DenseTests (modulus k) tiles A P K c d

theorem dense_to_sample (ht : t < k) (tp : 1 ≤ t)
    (cp : 0 < c) (cs : c ≤ 1) :
    ∀ᶠ h : ℕ in atTop, ∀ β ξ : ℝ, 0 < β → 0 < ξ → ∀ κ p, 1 ≤ κ →
      ∀ᶠ n : ℕ in atTop, ∀ D C α C₀, (toll k C:ℝ)*ξ ≤ 1 →
      ∀ (G : Family n t) (F : Family n k) (tiles : Finset (Family n t)) (A : Family n t),
      DenseCandidates D C h α β c ξ C₀ G F tiles A →
        Reliable t κ p (Candidates D (2*C) h α (c/16) C₀ G F tiles A) := by
  filter_upwards [Poisson.list_detection ht tp (modulus k) cp cs] with h sample
  intro β ξ bp xp κ p kp
  filter_upwards [sample β ξ bp xp κ p kp] with n get
  rintro D C α C₀ pay G F tiles A ⟨sep,sh,sub,cover,check,
    P,inc,Z,M,low,few,menus,K,free,d,bd,test⟩
  have ok := get tiles A P K d sep sh sub cover test bd
  refine ok.mono ?_
  rintro Q ⟨V,v,S,keep,cov,size,Y,y,q,within,z,zp,deg,det⟩
  have budget : toll k C * delta (t-1) (A \ V) ≤ n := by
    have cost : (toll k C:ℝ) * delta (t-1) (A \ V) ≤ n := (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (toll k C))).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) pay)
    exact_mod_cast cost
  refine ⟨V,v,S,keep.outside,fun _ m _ i => sep _ (keep.kept_sub m) _ (keep.kept_sub i),
    fun _ m => sh _ (keep.kept_sub m),keep.inc,cov,check.2 S V keep size,?_,
    P ∩ V,Z,M,low,few,?_,Y,q,inter_subset_right,
    test.free.symm.mono inter_subset_left (Thin.cover_le y),legal_sub free y within,z,zp,deg,det⟩
  · intro i m
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ v))).trans (check.1 i m)
  intro e a live out
  exact keep_many ht inc (menus _ (mem_sdiff.mp a).1 live out) budget

theorem ready_of_dense (ht : t < k) (tp : 1 ≤ t)
    (cp : 0 < c) (cs : c ≤ 1) (bp : 0 < C₀) :
    ∀ᶠ h : ℕ in atTop, Admissible h k t 1 → ∀ α β ξ : ℝ, 0 < α → 0 < β → 0 < ξ →
      ∀ κ p, 1 ≤ κ → ∀ᶠ n : ℕ in atTop, ∀ D C, (toll k C:ℝ)*ξ ≤ 1 →
      ∀ (G : Family n t) (F : Family n k) (tiles : Finset (Family n t)) (A : Family n t),
      DenseCandidates D C h α β c ξ C₀ G F tiles A → Ready D (2*C) κ p G F tiles A := by
  filter_upwards [dense_to_sample ht tp cp cs,
    ready_of_candidates ht tp (by positivity : 0 < c/16) bp] with h one two
  intro adm α β ξ ap vp xp κ p kp
  filter_upwards [one β ξ vp xp κ p kp,two adm α ap] with n l r
  intro D C cost G F tiles A dense
  exact r D (2*C) κ p G F tiles A (l D C α C₀ cost G F tiles A dense)

end
end Designs.Trials
