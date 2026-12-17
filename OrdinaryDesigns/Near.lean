module

public import OrdinaryDesigns.Restrict

@[expose] public section
namespace Designs
open Finset Residual
open scoped Classical
noncomputable section

namespace Pad
variable {n z k t M κ : ℕ}

theorem up_rows (h : n ≤ z) (P : Family n k) :
    covered t (P.map (up h k)) ⊆ (covered t P).map (up h t) := by
  intro f hf
  have pos := (mem_filter.mp hf).2
  obtain ⟨T,hT⟩ := card_pos.mp pos
  obtain ⟨hP,inc⟩ := mem_filter.mp hT
  obtain ⟨U,_,rfl⟩ := mem_map.mp hP
  obtain ⟨e,rfl⟩ := (old_face h).mp (inc.trans (up_old h U))
  rw [degree_up] at pos
  exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,pos⟩,rfl⟩

theorem up_sparse (h : n ≤ z) (P : Family n k) :
    delta (t-1) (covered t (P.map (up h k))) ≤ delta (t-1) (covered t P) := by
  apply le_trans _ (delta_up h (covered t P) _)
  exact Finset.sup_le fun e _ =>
    (degree_mono (up_rows h P) e.val).trans (degree_le_delta _ e)

/-- Auxiliary packing only for removing prescribed missing rows. No
randomness from the actual lists is spent on its construction. -/
theorem witness {P : Family n k → Prop} (hn : k ≤ n) (hn' : 2 ≤ n) (hk : t ≤ k)
    (ok : Reliable t 1 1 P) : ∃ X, P X := by
  have err := ok n (by rw [one_mul]; exact Nat.lt_two_pow_self.le)
  by_contra! no
  simp only [no,not_false_eq_true,filter_true,card_univ,pow_one] at err
  have pos := lists_pos (m := n) hk hn
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < n from hn') pos
  rw [one_mul] at lt
  exact lt.not_ge err

theorem pad_rate {P : Family n k} {V : Family n t} {F : Family n k} {C L : ℕ}
    (h : n ≤ z) (size : z ≤ n^2) (hk : t ≤ k) (ht : 1 ≤ t) (hn : k ≤ n)
    (adm : Admissible z k t 1) (sol : SolvesAt z k t 1 (2*κ) M C)
    (hc : C ≤ 2*L) (hf : C * delta t F ≤ B n k t)
    (pack : IsPacking t P) (small : 2*L * delta (t-1) (covered t P) ≤ n)
    (serve : ∀ e ∈ V, degree P e.val = 1)
    (room : 2*L*((z-n)*(d k t+1)) ≤ n) :
    Reliable t κ M (Near L V F) := by
  let P' := P.map (up h k)
  have s : C * delta (t-1) (covered t P') ≤ z :=
    (Nat.mul_le_mul hc (up_sparse h P)).trans (small.trans h)
  have f : C * delta t (F.map (up h k)) ≤ B z k t :=
    (Nat.mul_le_mul_left _ (delta_up h F _)).trans (hf.trans
      (Nat.choose_le_choose _ (Nat.sub_le_sub_right h t)))
  have div := remaining_divisible adm ((delta_up h P t).trans pack)
  have full (e : Face z t) (he : e ∉ covered t P') : remaining 1 P' e = 1 := by
    have none : ¬0 < degree P' e.val := fun pos => he (mem_filter.mpr ⟨mem_univ _,pos⟩)
    rw [remaining,Nat.eq_zero_of_not_pos none,Nat.sub_zero]
  have prob := sol _ s _ (fun _ => Nat.sub_le _ _) full div _ f
  exact transfer h size hk (hn.trans h) prob fun _ _ coupled =>
    restrict_fill h ht hk room small serve coupled

end Pad

open Pad in
/-- Near-packing is derived from the one-copy problem and the proved
sparse-request theorem. No separate partial matching theorem is assumed. -/
theorem near_at {k t : ℕ} (unit : UnitRowsAt k t) : NearPackingAt k t := by
  intro κ M L hk ht hκ hm hl
  obtain ⟨C,hC,n₁,sol⟩ := unit (2*κ) M hk ht (by omega) hm
  let H := C+L
  obtain ⟨D,_,n₂,get⟩ := sparse_requests k t 1 1 (2*H) hk ht le_rfl le_rfl
    (by unfold H; omega)
  obtain ⟨c,nearby'⟩ := nearby hk.le ht
  refine ⟨C+D,by omega,n₁+n₂+k+c+2*H*(c*(d k t+1))+2,?_⟩
  intro n hn U hu F hf
  have budget : 2*H*(c*(d k t+1)) ≤ n := by omega
  have h0 : 0 ≤ 2*H*(c*(d k t+1)) := Nat.zero_le _
  have hn' : 2 ≤ n := by omega
  have kn : k ≤ n := by omega
  obtain ⟨z,h,zle,adm⟩ := nearby' n kn
  have size : z ≤ n^2 := zle.trans ((show n+c ≤ 2*n by omega).trans
    (by rw [sq]; exact Nat.mul_le_mul_right n hn'))
  have room := (Nat.mul_le_mul_left (2*H) (Nat.mul_le_mul_right (d k t+1)
    (show z-n ≤ c by omega))).trans budget
  have sparse := (Nat.mul_le_mul_right (delta (t-1) U) (show D ≤ C+D by omega)).trans hu
  have f := (Nat.mul_le_mul_right (delta t F) (show D ≤ C+D by omega)).trans hf
  have f' := (Nat.mul_le_mul_right (delta t F) (show C ≤ C+D by omega)).trans hf
  obtain ⟨_,P,_,_,pack,serve,small⟩ := witness kn hn' hk.le
    (get n (by omega) U sparse U (Subset.refl _) F f)
  have each (e : Face n t) (he : e ∈ U) : degree P e.val = 1 := by simpa [he] using serve e he
  have est := pad_rate h size hk.le ht kn adm (sol z (by omega)) (by unfold H; omega)
    f' pack small each room
  apply est.mono
  rintro X ⟨Q,dj,sub,q,avoid,miss⟩
  exact ⟨Q,dj,sub,q,avoid,(Nat.mul_le_mul_right _ (show L ≤ H by unfold H; omega)).trans miss⟩

theorem near_of_unit (unit : UnitRows) : NearPacking :=
  fun k t => near_at (unit k t)

theorem residual_of_unit (unit : UnitRows) : SolveResidual :=
  solve_residual_of_unit_near_requests unit (near_of_unit unit) sparse_requests

/-- Full shared statement from a one-copy list decomposition and the checks
on independent marked draws. -/
theorem prescribing_of_unit_and_checks (unit : UnitRows) (checks : SparseChecks) : Prescribing :=
  prescribing_of_residual_and_checks (residual_of_unit unit) checks

end
end Designs
