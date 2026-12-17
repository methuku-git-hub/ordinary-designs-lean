module

public import OrdinaryDesigns.Resources

@[expose] public section
namespace Designs.Residual
open Finset
noncomputable section

variable {n k t κ M C L v : ℕ} {P Q F X Y : Family n k} {U : Family n t}
  {g : Face n t → ℕ}

/-- Rows missed by the partial packing outside U. -/
def holes (U : Family n t) (P : Family n k) : Family n t := univ \ (U ∪ covered t P)

def Near (L : ℕ) (U : Family n t) (F X : Family n k) : Prop :=
  ∃ P : Family n k, Disjoint P F ∧ P ⊆ X ∧ IsPacking t P ∧
    (∀ e ∈ U, degree P e.val = 0) ∧ L * delta (t-1) (holes U P) ≤ n

def Serve (L : ℕ) (V W : Family n t) (F X : Family n k) : Prop :=
  ∃ Q : Family n k, Disjoint Q F ∧ Q ⊆ X ∧ IsPacking t Q ∧
    (∀ e ∈ V, degree Q e.val = if e ∈ W then 1 else 0) ∧
    L * delta (t-1) (covered t Q) ≤ n

/-- Only existence of an almost-cover on independent lists is needed here. -/
def NearPacking : Prop :=
  ∀ k t κ M L : ℕ, k > t → 1 ≤ t → 1 ≤ κ → 1 ≤ M → 1 ≤ L →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ U : Family n t,
      C * delta (t-1) U ≤ n → ∀ F : Family n k, C * delta t F ≤ B n k t →
      Reliable t κ M (Near L U F)

/-- A packing serving a sparse set of unit requests, with no other row
of the protected set touched. Each request needs only one block. -/
def SparseRequests : Prop :=
  ∀ k t κ M L : ℕ, k > t → 1 ≤ t → 1 ≤ κ → 1 ≤ M → 1 ≤ L →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ V : Family n t,
      C * delta (t-1) V ≤ n → ∀ W ⊆ V, ∀ F : Family n k,
      C * delta t F ≤ B n k t → Reliable t κ M (Serve L V W F)

def requests (U : Family n t) (P : Family n k) (g : Face n t → ℕ) (v : ℕ) :=
  (U ∪ holes U P).filter fun e => g e = v+1

theorem missed_iff (e : Face n t) :
    e ∈ U ∪ holes U P ↔ e ∈ U ∨ degree P e.val = 0 := by
  by_cases h : e ∈ U
  · simp [h]
  simp [holes,covered,h]

/-- Remove one layer of a bounded demand vector. Missing rows are served
only if their original demand was maximal. Other rows can afford two units
since the old maximum is at least two. -/
theorem reduce_max (hv : 1 ≤ v) (le : ∀ e, g e ≤ v+1) (off : ∀ e, e ∉ U → g e = v+1)
    (pp : IsPacking t P) (avoid : ∀ e ∈ U, degree P e.val = 0)
    (qq : IsPacking t Q) (dj : Disjoint P Q)
    (serve : ∀ e ∈ U ∪ holes U P, degree Q e.val =
      if e ∈ requests U P g v then 1 else 0) :
    (∀ e, degree (P ∪ Q) e.val ≤ g e) ∧
    (∀ e, debit g (P ∪ Q) e ≤ v) ∧
    (∀ e, e ∉ U ∪ covered t Q → debit g (P ∪ Q) e = v) := by
  have step (e : Face n t) :
      degree (P ∪ Q) e.val ≤ g e ∧ debit g (P ∪ Q) e ≤ v ∧
        (e ∉ U ∪ covered t Q → debit g (P ∪ Q) e = v) := by
    unfold debit
    rw [degree_union dj]
    have b := le e
    have p : degree P e.val ≤ 1 := (degree_le_delta P e).trans pp
    have q : degree Q e.val ≤ 1 := (degree_le_delta Q e).trans qq
    have outer : e ∉ U ∪ covered t Q → g e = v+1 ∧ degree Q e.val = 0 := by
      intro h
      exact ⟨off e (fun he => h (mem_union_left _ he)),Nat.eq_zero_of_not_pos
        (fun pos => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pos⟩)))⟩
    by_cases h : e ∈ U ∪ holes U P
    · have z : degree P e.val = 0 := (missed_iff _).mp h |>.elim (avoid e) id
      have f := serve e h
      simp only [requests,mem_filter,h,true_and] at f
      refine ⟨?_,?_,fun he => ?_⟩
      · split at f <;> omega
      · split at f <;> omega
      obtain ⟨g',q'⟩ := outer he
      split at f <;> omega
    have a := mt (missed_iff (U := U) (P := P) e).mpr h
    have z := off e (fun he => a (Or.inl he))
    have nz : degree P e.val ≠ 0 := fun he => a (Or.inr he)
    refine ⟨by omega,by omega,fun he => ?_⟩
    obtain ⟨g',q'⟩ := outer he
    omega
  exact ⟨fun e => (step e).1,fun e => (step e).2.1,fun e => (step e).2.2⟩

theorem combine_sparse {A B : Family n t}
    (ha : 2*C*delta (t-1) A ≤ n) (hb : 2*C*delta (t-1) B ≤ n) :
    C * delta (t-1) (A ∪ B) ≤ n := by
  apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at ha hb
  omega

theorem combine_ban {R : Family n k}
    (ha : 2*C*delta t F ≤ B n k t) (hb : 4*C ≤ B n k t) (load : delta t R ≤ 2) :
    C * delta t (F ∪ R) ≤ B n k t := by
  apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at ha
  have h := Nat.mul_le_mul_left C load
  rw [Nat.mul_comm C 2] at h
  omega

end
end Designs.Residual
