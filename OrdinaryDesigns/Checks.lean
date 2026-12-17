module

public import OrdinaryDesigns.Tape
public import OrdinaryDesigns.Replacement
public import OrdinaryDesigns.Sampling

@[expose] public section
namespace Designs
open Finset
open scoped Classical
noncomputable section

namespace Draw

variable {n k t h m J K κ u : ℕ} {a : Schedule h} {F : Family n k}

/-- Checks on an independent word alone. The cuts c are draw positions and
the seed and availability tests use only the allowed blocks seen so far. -/
structure Passed (t J K : ℕ) (a : Schedule h) (F : Family n k)
    (S : Stage a → Family n k) (E : Family n t) (Y : Pair n k t m a)
    (x : History n k) (c : Stage a → ℕ) : Prop where
  disj : Pairwise fun i j => Disjoint (S i) (S j)
  clean : ∀ i, Disjoint (S i) F
  load : ∀ i, delta t (S i) ≤ step a i
  sparse : ∀ i, J * K * delta (t-1) (covered t (S i)) ≤ n
  full : ∀ i, ∀ e ∈ E, degree (S i) e.val = step a i
  rooted : ∀ i, ∀ T ∈ S i, ∃ e ∈ E, e.val ⊆ T.val
  available : ∀ i, S i ⊆ through F x (c i)
  increasing : Monotone c
  early : ∀ i, ∀ j < c i, ¬ MinDegree t (level a i) (through F x j)
  positions : ∀ i j e l, e ∉ E → (Y.2 j e l).val ∉ F → (Y.2 j e l).val ∈ through F x (c i)

/-- The remaining estimate concerns independent draws, before coupling to
an ordering. The good checks must leave the selected entries replaceable. -/
def IndependentChecks (t J K κ u : ℕ) (a : Schedule h) (F : Family n k) : Prop :=
  ∃ m : ℕ, n ≤ 2 ^ (κ*m) ∧ ∃ d b : ℕ, 0 < (tapes b n k d).card ∧
  ∃ S : Sample b n k → Stage a → Family n k,
  ∃ E : Sample b n k → Family n t,
  ∃ Y : Sample b n k → Pair n k t m a,
  ∃ A ⊆ tapes b n k d, 2*u * (tapes b n k d \ A).card ≤ (tapes b n k d).card ∧
    (∃ γ : Type, ∃ D : Sample b n k → γ,
      (∀ z w, D z = D w → S z = S w ∧ E z = E w) ∧ Replaceable A D E Y) ∧
    (∀ z ∈ A, ∃ c, Passed t J K a F (S z) (E z) (Y z) z.2 c ∧
      ∀ i, ∀ y : History n k, y.take (c i) = z.2.take (c i) →
        let w := (z.1,y)
        E w = E z ∧ Y w = Y z ∧ ∀ j ≤ i, S w j = S z j)

theorem couple (raw : IndependentChecks t J K κ u a F) : ReservedExperiment t J K κ u a F := by
  obtain ⟨m,hm,d,b,ne,S,E,Y,A,sub,err,⟨γ,D,obs,slots⟩,check⟩ := raw
  let q := Fintype.card ↥(tapes b n k d)
  let e : Fin q ≃ ↥(tapes b n k d) := (Fintype.equivFin _).symm
  have hq : 0 < q := by simpa [q] using ne
  have law := reserved_law (fun z w eq => (obs z w eq).2) slots
  refine ⟨m,hm,q,hq,S ∘ play F e,E ∘ play F e,Y ∘ play F e,
    (space q F).filter (fun z => play F e z ∈ A),filter_subset _ _,play_error F e A err,
    ⟨γ,D ∘ play F e,fun _ _ eq => obs _ _ eq,play_law F e A sub law⟩,?_⟩
  intro z hz
  obtain ⟨hz,ha⟩ := mem_filter.mp hz
  have hw := (mem_product.mp hz).2
  obtain ⟨c,p,read⟩ := check (play F e z) ha
  let r := fun i => (through F (play F e z).2 (c i)).card
  have eq (i : Stage a) : H z.2 (r i) = through F (play F e z).2 (c i) :=
    (replay hw (e z.1).val.2 (c i)).2.1
  refine ⟨r,⟨p.disj,p.clean,p.load,p.sparse,p.full,p.rooted,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i
    rw [eq]
    exact p.available i
  · intro i j ij
    exact card_le_card (through_mono _ _ (p.increasing ij))
  · exact fun i => (replay hw (e z.1).val.2 (c i)).1
  · exact fun i => early (x := (e z.1).val.2) hw (p.early i)
  · intro i j f l hf hb
    rw [eq]
    exact p.positions i j f l hf hb
  intro i
  exact read i _ (replay hw (e z.1).val.2 (c i)).2.2

end Draw

/-- Existence of observable checks with a small failure set under independent
uniform sampling with replacement, as required in Sections 3 and 4.1. -/
def SparseChecks : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ κ : ℕ, 1 ≤ κ ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ K u : ℕ, 1 ≤ K → 1 ≤ u → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t → Draw.IndependentChecks t J K κ u a F

theorem reserve_of_checks (checks : SparseChecks) : ReservePositions := by
  intro k t h hk ht hh
  obtain ⟨κ,hκ,j,chooseJ⟩ := checks k t h hk ht hh
  refine ⟨κ,hκ,j,?_⟩
  intro J hj K u hK hu
  obtain ⟨n₀,large⟩ := chooseJ J hj K u hK hu
  exact ⟨n₀,fun n hn a ha F hf => Draw.couple (large n hn a ha F hf)⟩

theorem prescribing_of_residual_and_checks (residual : SolveResidual) (checks : SparseChecks) :
    Prescribing := prescribing_of_residual_and_reserve residual (reserve_of_checks checks)

end
end Designs
