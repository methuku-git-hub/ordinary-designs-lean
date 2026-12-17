module

public import OrdinaryDesigns.RemoveRows
public import OrdinaryDesigns.ServeMarks
public import OrdinaryDesigns.Higher

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual Extension
open scoped Classical
noncomputable section

variable {n k t D C κ M A : ℕ} {G V R P : Family n t} {X Y F : Family n k}
  {g : Face n t → ℕ}

/-- Before treating Z, every live row outside Z already has its menu of extensions. -/
def BeforeRows (D C : ℕ) (g : Face n t → ℕ) (F X : Family n k) : Prop :=
  ∃ R P G Z : Family n t, Absorbs R P F X ∧ Disjoint G R ∧ Dense D G ∧
    Partial g (loadOf (R ∪ G)) F X ∧ Z ⊆ G ∧ D * delta (t-1) Z ≤ n ∧
      ∀ e ∈ G, e ∉ Z → Many C P F e

theorem serve_rows (ht : 1 ≤ t) (hk : t < k) (one : ∀ e, g e ≤ 1)
    (ab : Absorbs R P F X) (dj : Disjoint G R) (dense : Dense (2*D) G)
    (step : Partial g (loadOf (R ∪ G)) F X)
    (menus : ∀ e ∈ G, e ∉ V → Many C P F e)
    (service : Serve (2*D) V V (Repair.ban G F) Y) :
    Pilot D C g F (X ∪ Y) := by
  obtain ⟨Q,f,inc,pack,roots,cap⟩ := service
  have leg : Q ⊆ legal G F := by
    intro T h
    by_contra b
    exact disjoint_left.mp f h (mem_sdiff.mpr ⟨mem_univ _,b⟩)
  have pay := Partial.keep dj sdiff_subset (Repair.partial_pack leg inc pack)
  refine ⟨R,P,G \ covered t Q,absorbs_mono ab subset_union_left,
    dj.mono_left sdiff_subset,dense_remove ht dense cap,chain hk.le one step pay,?_⟩
  intro e he
  obtain ⟨live,no⟩ := mem_sdiff.mp he
  apply menus e live
  intro h
  exact no (mem_filter.mpr ⟨mem_univ _,by rw [roots e h,ite_eq_left h]; exact Nat.one_pos⟩)

def requestSize (k t κ M D : ℕ) :=
  Repair.budget k t κ M + 2*D*(d k t+1)

def margin (k t κ M D : ℕ) :=
  2*D + Repair.need k t (Repair.speed t κ M) + 2*requestSize k t κ M D ^ t

theorem clear_rows (hk : t < k) (ht : 1 ≤ t) (hn : 2*(k+t) ≤ n)
    (ha : requestSize k t κ M D ≤ n) (one : ∀ e, g e ≤ 1)
    (h : BeforeRows (margin k t κ M D) C g F X)
    (f : Repair.need k t (Repair.speed t κ M) * delta t F ≤ B n k t) :
    Reliable t κ M (fun Y => Pilot D C g F (X ∪ Y)) := by
  obtain ⟨R,P,G,V,ab,dj,dense,step,sub,small,menus⟩ := h
  have bound (e) (he : e ∈ V) := Repair.local_count hk hn
    (Repair.weaken (by unfold margin; omega) dense) f e (sub he)
  have z := (Nat.mul_le_mul_right _ (show 2*requestSize k t κ M D^t ≤ margin k t κ M D by
    unfold margin; omega)).trans small
  have serve : Reliable t κ M (Serve (2*D) V V (Repair.ban G F)) :=
    Request.requests_at hk ht (by omega) ha (by unfold requestSize Repair.budget; omega)
      (by unfold requestSize Repair.budget; omega) bound z (Subset.refl _)
      (by unfold requestSize; omega) rfl
  exact serve.mono fun _ => serve_rows ht hk one ab dj
    (Repair.weaken (by unfold margin; omega) dense) step menus

/-- The reserve construction with the lower faces already processed. -/
def ThroughFaces (k t κ M : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ U : Family n t, A * delta (t-1) U ≤ n →
    ∀ g : Face n t → ℕ, (∀ e, g e ≤ 1) → (∀ e, e ∉ U → g e = 1) → Divisible k g →
    ∀ F : Family n k, A * delta t F ≤ B n k t →
      Reliable t κ M (BeforeRows D C g F)

theorem through_rows (hk : t < k) (ht : 1 ≤ t) (hm : 1 ≤ M)
    (reserve : ThroughFaces k t (3*κ) (M*2)) : ReserveLinks k t κ M := by
  intro D hd
  obtain ⟨A,C,a,c,n₀,h⟩ := reserve (margin k t (3*κ) (M*2) D) (by unfold margin; omega)
  let E := Repair.need k t (Repair.speed t (3*κ) (M*2))
  refine ⟨A+E,C,by omega,c,n₀+2^κ+1+2*(k+t)+requestSize k t (3*κ) (M*2) D,?_⟩
  intro n hn U hu g one off dvd F hf
  have z : 0 ≤ 2^κ := Nat.zero_le _
  have first := h n (by omega) U ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hu)
    g one off dvd F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  refine bind (by omega) first (fun X hx => ?_) (fun s => pilot_mono s) hm
  exact clear_rows hk ht (by omega) (by omega) one hx
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)

end
end Designs.Reserve
