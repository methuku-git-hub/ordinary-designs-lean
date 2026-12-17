module

public import OrdinaryDesigns.Layer
public import OrdinaryDesigns.Checks

@[expose] public section
namespace Designs
open Finset
noncomputable section

namespace Residual

variable {n k t κ M v C D : ℕ}

def UnitRowsAt (k t : ℕ) : Prop :=
  ∀ κ M : ℕ, k > t → 1 ≤ t → 1 ≤ κ → 1 ≤ M → Solves k t 1 κ M

def NearPackingAt (k t : ℕ) : Prop :=
  ∀ κ M L : ℕ, k > t → 1 ≤ t → 1 ≤ κ → 1 ≤ M → 1 ≤ L →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ U : Family n t,
      C * delta (t-1) U ≤ n → ∀ F : Family n k, C * delta t F ≤ B n k t →
      Reliable t κ M (Near L U F)

theorem SolvesAt.relax (sol : SolvesAt n k t v κ M C) (le : C ≤ D) :
    SolvesAt n k t v κ M D := by
  intro U hu g b off div F hf
  exact sol U ((Nat.mul_le_mul_right _ le).trans hu) g b off div F
    ((Nat.mul_le_mul_right _ le).trans hf)

/-- One partial packing, one sparse family of requests and the induction
hypothesis use three disjoint portions of every list. -/
theorem step (near : NearPackingAt k t) (serve : SparseRequests)
    (hk : k > t) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hm : 1 ≤ M) (hv : 1 ≤ v)
    (ih : Solves k t v (3*(3*κ)) (M*2*2)) :
    Solves k t (v+1) κ M := by
  obtain ⟨C,hC,n₁,solve⟩ := ih
  obtain ⟨D,hD,n₂,getQ⟩ := serve k t (3*(3*κ)) (M*2*2) (2*C) hk ht
    (by omega) (by omega) (by omega)
  obtain ⟨L,_,n₃,getP⟩ := near (3*κ) (M*2) (2*D) hk ht
    (by omega) (by omega) (by omega)
  let T := 2*C+2*D+L
  refine ⟨T,by unfold T; omega,n₁+n₂+n₃+k+4*T+2^κ+2^(3*κ)+1,?_⟩
  intro n hn U hu g le off div F hf
  have power₁ : 0 ≤ (2:ℕ)^κ := Nat.zero_le _
  have power₂ : 0 ≤ (2:ℕ)^(3*κ) := Nat.zero_le _
  have big : 4*T ≤ B n k t :=
    (choose_grows (4*T) (k-t) (by omega)).trans (Nat.choose_le_choose _ (by omega))
  have smallU (c : ℕ) (h : c ≤ T) := (Nat.mul_le_mul_right (delta (t-1) U) h).trans hu
  have smallF (c : ℕ) (h : c ≤ T) := (Nat.mul_le_mul_right (delta t F) h).trans hf
  have first := getP n (by omega) U (smallU L (by unfold T; omega)) F
    (smallF L (by unfold T; omega))
  refine bind (by omega) first ?_ (fun h => fill_mono h) hm
  rintro X ⟨P,dj,inc,pack,avoid,miss⟩
  have vsmall := combine_sparse (smallU (2*D) (by unfold T; omega)) miss
  have fsmall := combine_ban (smallF (2*D) (by unfold T; omega))
    ((Nat.mul_le_mul_left 4 (show D ≤ T by unfold T; omega)).trans big)
    (show delta t P ≤ 2 from le_trans pack (by decide))
  have second := getQ n (by omega) _ vsmall (requests U P g v) (filter_subset _ _) _ fsmall
  refine bind (by omega) second ?_ (fun h => fill_mono
    (union_subset_union (Subset.refl X) h)) (by omega)
  rintro Y ⟨Q,fresh,use,qq,req,sparse⟩
  obtain ⟨qf,qp⟩ := disjoint_union_right.mp fresh
  obtain ⟨cost,bound,outside⟩ := reduce_max hv le off pack avoid qq qp.symm req
  have u' := combine_sparse (smallU (2*C) (by unfold T; omega)) sparse
  have load : delta t (P ∪ Q) ≤ 2 :=
    (delta_union _ _ _).trans (Nat.add_le_add pack qq)
  have f' := combine_ban (smallF (2*C) (by unfold T; omega))
    ((Nat.mul_le_mul_left 4 (show C ≤ T by unfold T; omega)).trans big) load
  have last := solve n (by omega) _ u' _ bound outside (debit_divisible div cost) _ f'
  apply last.mono
  intro Z rest
  rw [← union_assoc]
  exact fill_debit (disjoint_union_left.mpr ⟨dj,qf⟩) (union_subset_union inc use) cost rest

theorem bounded (unit : UnitRowsAt k t) (near : NearPackingAt k t) (serve : SparseRequests)
    (hk : k > t) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hm : 1 ≤ M) (hv : 1 ≤ v) :
    Solves k t v κ M := by
  induction v generalizing κ M with
  | zero => omega
  | succ v ih =>
    by_cases e : v = 0
    · subst v
      exact unit κ M hk ht hκ hm
    exact step near serve hk ht hκ hm (by omega) (ih (by omega) (by omega) (by omega))

/-- One choice of the constants works for all indices at most h. -/
theorem uniform (unit : UnitRowsAt k t) (near : NearPackingAt k t) (serve : SparseRequests)
    (hk : k > t) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (h : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v, 1 ≤ v → v ≤ h → SolvesAt n k t v κ 2 C := by
  induction h with
  | zero => exact ⟨1,le_rfl,0,fun _ _ _ h1 h0 => by omega⟩
  | succ h ih =>
    obtain ⟨C,hC,n₁,prev⟩ := ih
    obtain ⟨D,_,n₂,last⟩ := bounded unit near serve hk ht hκ (show 1 ≤ 2 by decide)
      (show 1 ≤ h+1 by omega)
    refine ⟨C+D,by omega,n₁+n₂,?_⟩
    intro n hn v hv vh
    by_cases e : v = h+1
    · subst v
      exact (last _ (by omega : n ≥ n₂)).relax (by omega)
    exact (prev n (by omega) v hv (by omega)).relax (by omega)

end Residual

open Residual in
theorem solve_at {k t : ℕ} (unit : UnitRowsAt k t) (near : NearPackingAt k t)
    (serve : SparseRequests) : SolveResidualAt k t := by
  intro h κ hk ht _ hκ
  obtain ⟨C,hC,n₀,ok⟩ := uniform unit near serve hk ht hκ h
  refine ⟨C,hC,n₀,?_⟩
  intro n hn v hv vh U hu g le off div F hf m size
  have b := ok n hn v hv vh U hu g le off div F hf m size
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) b
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx ⊢
  exact hx

open Residual in
theorem solve_residual_of_unit_near_requests (unit : UnitRows) (near : NearPacking)
    (serve : SparseRequests) : SolveResidual :=
  fun k t => solve_at (unit k t) (near k t) serve

/-- Current list-only reduction of the full shared statement. -/
theorem prescribing_of_unit_near_requests_checks (unit : Residual.UnitRows)
    (near : Residual.NearPacking) (serve : Residual.SparseRequests)
    (checks : SparseChecks) : Prescribing :=
  prescribing_of_residual_and_checks (solve_residual_of_unit_near_requests unit near serve) checks

end
end Designs
