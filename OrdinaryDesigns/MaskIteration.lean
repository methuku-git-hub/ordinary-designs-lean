module

public import OrdinaryDesigns.MaskSeries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

variable {H : ι → Family n t} {J : ι → Family n k} {v : ι → Face n k → ℝ} {m : ℕ}

theorem Series.weaken (h : Series H J r m a p δ) (l : δ ≤ ε) :
    Series H J r m a p ε := by
  obtain ⟨α,i,D,X,P,V,c,u,b,z,g⟩ := h
  exact ⟨α,i,D,X,P,V,c,u,b,z,fun j =>
    ⟨(g j).1,fun _ sub s => ((g j).2 _ sub s).trans l⟩⟩

theorem PairBound.mono (h : PairBound t K w δ) (l : δ ≤ ε) : PairBound t K w ε :=
  fun e u ne => (h e u ne).trans l

theorem iteration (ht : t ≤ k) (r m : ℕ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} [Fintype ι] {n : ℕ}
      {H : ι → Family n t} {J : ι → Family n k} {F : Family n k}
      {v : ι → Face n k → ℝ} {a p C : ℝ},
      (∀ j, Weights (H j) F (J j) (v j) C) →
      0 ≤ a → a ≤ 1 → 0 < p → p ≤ 1 → (∀ j B, a*v j B ≤ p) →
      (∀ j, PairBound t (J j) (v j) δ) → Series H J r m a p ε := by
  induction r generalizing ε m with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro ι inst n H J F v a p C _ _ _ hp _ _ _
    exact start H J m a hp ep
  | succ r ih =>
    obtain ⟨z,u,zp,up,small,cost⟩ := tolerance (k.choose t) m ep
    obtain ⟨δ,dp,work⟩ := ih (m+2*k.choose t) up
    refine ⟨min u δ,lt_min up dp,?_⟩
    intro ι inst n H J F v a p C weights ap al hp hl cap pairs
    have old := work weights ap al hp hl cap (fun j => (pairs j).mono (min_le_right _ _))
    exact (Series.step (m := m) ht weights ap al hp hl cap
      (fun j => (pairs j).mono (min_le_left _ _)) up zp small old).weaken cost

theorem Accurate.count [Fintype α] {D : Die α} {V : α → Family n t}
    (h : Accurate D V A 1 s ε) (sub : ∀ i, V i ⊆ A) (sp : 0 ≤ s) (ep : 0 ≤ ε) :
    D.avg (fun i => ((V i).card:ℝ)) ≤ (s+ε)*(n:ℝ)^t := by
  rw [D.size]
  have mass (e : Face n t) (_ : e ∈ univ) : D.prob (fun i => e ∈ V i) ≤ s+ε := by
    by_cases a : e ∈ A
    · exact h.one le_rfl a
    rw [D.never (fun i m => a (sub i m))]
    positivity
  apply (sum_le_sum mass).trans
  rw [sum_const,nsmul_eq_mul,mul_comm,card_univ,face_count,N]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)

theorem Series.approx (h : Series H J r 1 a p ε) (ap : 0 ≤ a) (ep : 0 ≤ ε) :
    ∃ (α : Type) (_ : Fintype α) (D : Die α) (X : α → Family n k) (P : ι → α → Family n k),
      Spread D X (2^r*p) ∧ (∀ i, delta t (X i) ≤ r) ∧
      ∀ j, (∀ i, IsPacking t (P j i) ∧ P j i ⊆ J j ∧ P j i ⊆ X i) ∧
        D.avg (fun i => (((H j \ covered t (P j i)).card):ℝ)) ≤
          (density (k.choose t) a r + ε)*(n:ℝ)^t + r*charge k t n p := by
  obtain ⟨α,i,D,X,P,V,c,u,b,z,g⟩ := h
  refine ⟨α,i,D,X,P,u,b,?_⟩
  intro j
  obtain ⟨f,acc⟩ := g j
  refine ⟨fun i => ⟨(f i).pack,(f i).ok,(f i).seen⟩,?_⟩
  apply (D.mono (fun i => (f i).missing)).trans
  rw [D.add]
  exact add_le_add (acc.count (fun i => (f i).inside) (density_bounds ap _ _).1 ep) z

end
end Designs.Masks
