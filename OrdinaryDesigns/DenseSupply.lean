module

public import OrdinaryDesigns.LowerInputs
public import OrdinaryDesigns.MatchingStep

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section

variable {k t κ p : ℕ}

theorem before_mono {n b C : ℕ} {g : Face n t → ℕ} {F X Y : Family n k}
    (sub : X ⊆ Y) (h : BeforeRows C b g F X) : BeforeRows C b g F Y := by
  obtain ⟨R,P,G,Z,ab,dj,hd,⟨Q,good,inc,eq⟩,s,a,m⟩ := h
  exact ⟨R,P,G,Z,absorbs_mono ab sub,dj,hd,⟨Q,good,inc.trans sub,eq⟩,s,a,m⟩

theorem supply_faces (hk : t < k) (ht : 1 ≤ t) (hp : 1 ≤ p)
    (low : Smaller k t (3*κ) (p*2+(t+1))) (res : Construction k t (3*κ) (p*2)) :
    Supplies k t κ p BeforeRows := by
  intro B₀ b₀
  obtain ⟨D,d₀,n₁,h⟩ := Link.uniform low
  let C := B₀ + D + Repair.need k t D
  let A := 2*D*Request.cost k + 3*C*(d k t+1) + 1
  have c : 1 ≤ C := by unfold C; omega
  have pos : 1 ≤ faceMargin t A C := by unfold faceMargin; omega
  obtain ⟨E,b,e₀,b₁,n₂,s⟩ := res _ pos
  refine ⟨E+2*(3*C),b,by omega,b₁,n₁+n₂+2^κ+1+2*(k+t)+A,?_⟩
  intro n hn G host div F hf
  have z : 0 ≤ 2^κ := Nat.zero_le _
  have a := s n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
    F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  refine bind (by omega) a ?_ (fun sub => before_mono sub) hp
  intro X hx
  have u : B₀ ≤ C := by unfold C; omega
  have v : D ≤ C := by unfold C; omega
  have w : Repair.need k t D ≤ C := Nat.le_add_left _ _
  have q := face_step hk ht (by omega) (by omega : A ≤ n) (by unfold A; omega)
    (by unfold A; omega : 2*D*Request.cost k ≤ A) (by unfold A; omega : 3*C*(d k t+1) ≤ A)
    (h n (by omega)) (Repair.weaken (Nat.le_add_left _ _) host) div v c w
    ((Nat.mul_le_mul_right _ (show C ≤ E+2*(3*C) by omega)).trans hf) hx
  apply q.mono
  rintro Y ⟨R,P,W,Z,ab,dj,hd,step,inc,small,rich⟩
  exact ⟨R,P,W,Z,ab,dj,Repair.weaken u hd,step,inc,(Nat.mul_le_mul_right _ u).trans small,rich⟩

theorem supply_rows (hk : t < k) (ht : 1 ≤ t) (hp : 1 ≤ p)
    (res : Supplies k t (3*κ) (p*2) BeforeRows) : Supplies k t κ p Pilot := by
  intro D hd
  obtain ⟨A,C,a,c,n₀,h⟩ := res (margin k t (3*κ) (p*2) D) (by unfold margin; omega)
  let E := Repair.need k t (Repair.speed t (3*κ) (p*2))
  refine ⟨A+E,C,by omega,c,n₀+2^κ+1+2*(k+t)+requestSize k t (3*κ) (p*2) D,?_⟩
  intro n hn G host div F hf
  have z : 0 ≤ 2^κ := Nat.zero_le _
  have first := h n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
    div F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  refine bind (by omega) first (fun X hx => ?_) (fun s => pilot_mono s) hp
  exact clear_rows hk ht (by omega) (by omega) (fun e => by unfold loadOf; split <;> omega) hx
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)

theorem dense_law (hk : t < k) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hp : 1 ≤ p)
    (supply : Supplies k t (3*(3*κ)) (p*2*2) Pilot) : DenseLaw k t κ p := by
  let J := Sampling.cost (3*κ) t (p*2)
  have hj : 1 ≤ J := Sampling.cost_pos _ _ _
  obtain ⟨D,hD,law⟩ := partial_packing (κ := 3*(3*κ)) (M := p*2*2) hk ht (by omega) (by omega)
  obtain ⟨A,C,hA,hC,n₁,get⟩ := supply D hD
  have pos : 1 ≤ demand k t J C :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos (by decide) hj) hC))
  obtain ⟨n₂,run⟩ := law _ pos
  let N := 2^((3*κ)*(2*Sampling.width 1 (p*2*2) 2))
  refine ⟨A+D,by omega,n₁+n₂+2*k+4*C+capacity k C+2^(3*κ)+1+N+2^κ+1,?_⟩
  intro n hn G host div F hf
  have z : 0 ≤ 2^κ := Nat.zero_le _
  have z' : 0 ≤ 2^(3*κ) := Nat.zero_le _
  have z'' : 0 ≤ N := Nat.zero_le _
  have a := get n (by omega) G (Repair.weaken (Nat.le_add_right _ _) host)
    div F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  refine finish_prepared hk.le ht hp (H := 1) (D := 2) le_rfl le_rfl
    (by omega) (by omega : N < n) ?_
  apply bind (by omega) a _ (fun sub => Prepared.mono sub) (by omega)
  rintro X ⟨R,P,W,ab,dj,dense,first,rich⟩
  have b := run n (by omega) W dense F
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)
  exact b.mono (fun Z data => prepare_last hk ht (by omega) hC hj (by omega) (by omega)
    (fun e => by unfold loadOf; split <;> omega) div ab dj first rich data)

end
end Designs.Reserve
