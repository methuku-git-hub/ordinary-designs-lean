module

public import OrdinaryDesigns.LinkStage
public import OrdinaryDesigns.RowExceptions

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section

variable {n k t D C κ p : ℕ} {G R : Family n t} {M : Finset (Finset (Fin n))}
  {F X : Family n k}

def layer (s : ℕ) (M : Finset (Finset (Fin n))) : Family n s :=
  univ.filter fun e => e.val ∈ M

def SmallFaces (D t : ℕ) (M : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ M, S.Nonempty ∧ S.card < t) ∧
    ∀ s, 1 ≤ s → s < t → D * delta (s-1) (layer s M) ≤ n

theorem small_few (pos : 1 ≤ D) (h : SmallFaces D t M) : Few t (2^t*(n/D)) M := by
  intro U u
  let E (V : Finset (Fin n)) := univ.filter fun x : Fin n =>
    x ∉ V ∧ insert x V ∈ (layer (V.card+1) M).image Subtype.val
  have cover : closing M U ⊆ U.powerset.biUnion E := by
    intro x hx
    obtain ⟨_,out,S,hs,inc,no⟩ := mem_filter.mp hx
    have a : x ∈ S := by
      by_contra b
      exact no fun y hy => (mem_insert.mp (inc hy)).resolve_left (fun eq => b (eq ▸ hy))
    have sub : S.erase x ⊆ U := fun y hy =>
      (mem_insert.mp (inc (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    let e : Face n ((S.erase x).card+1) :=
      ⟨insert x (S.erase x),card_insert_of_notMem (notMem_erase _ _)⟩
    have he : e.val ∈ M := by change insert x (S.erase x) ∈ M; rwa [insert_erase a]
    exact mem_biUnion.mpr ⟨_,mem_powerset.mpr sub,mem_filter.mpr
      ⟨mem_univ _,notMem_erase _ _,mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩⟩
  have each (V : Finset (Fin n)) (_ : V ∈ U.powerset) : (E V).card ≤ n/D := by
    by_cases a : V.card+1 < t
    · rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (lost_le V (layer (V.card+1) M))).trans
        (h.2 _ (by omega) a)
    have z : E V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨e,he,_⟩ := mem_image.mp (mem_filter.mp hx).2.2
      exact a (e.property ▸ (h.1 _ (mem_filter.mp he).2).2)
    rw [z,card_empty]
    exact Nat.zero_le _
  apply (((card_le_card cover).trans card_biUnion_le).trans (sum_le_sum each)).trans
  rw [sum_const,Nat.nsmul_eq_mul,card_powerset]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u.le)

theorem remove_div (sub : R ⊆ G) (div : Divisible k (loadOf G))
    (dvd : Divisible k (loadOf R)) : Divisible k (loadOf (G \ R)) :=
  div_right sdiff_disjoint.symm (by rwa [union_comm,sdiff_union_of_subset sub]) dvd

/-- The portion of the reserve proposition used in the proof. The families
inside Absorbs are chosen once for all divisible deletions. -/
def Data (D C : ℕ) (G : Family n t) (F X : Family n k) :=
  ∃ R P Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    R ⊆ G ∧ Divisible k (loadOf R) ∧ D * delta (t-1) R ≤ n ∧
    Absorbs R P F X ∧ SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    ∀ e ∈ G \ R, Live M e.val → e ∉ Z → Many C P F e

theorem data_mono {Y : Family n k} (sub : X ⊆ Y) (h : Data D C G F X) : Data D C G F Y := by
  obtain ⟨R,P,Z,M,r,d,s,a,f,z,m⟩ := h
  exact ⟨R,P,Z,M,r,d,s,absorbs_mono a sub,f,z,m⟩

/-- Reserve construction on a dense complex for an arbitrary prescribed
positive coefficient in the list length. No divisibility assumption on G. -/
def Construction (k t κ p : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ E C : ℕ, 1 ≤ E ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Family n t, Dense E G → ∀ F : Family n k, E * delta t F ≤ B n k t →
      Reliable t κ p (Data D C G F)

def Supplies (k t κ p : ℕ)
    (P : {n : ℕ} → ℕ → ℕ → (Face n t → ℕ) → Family n k → Family n k → Prop) :=
  ∀ D : ℕ, 1 ≤ D → ∃ E C : ℕ, 1 ≤ E ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Family n t, Dense E G → Divisible k (loadOf G) →
    ∀ F : Family n k, E * delta t F ≤ B n k t →
      Reliable t κ p (P D C (loadOf G) F)

end
end Designs.Reserve
