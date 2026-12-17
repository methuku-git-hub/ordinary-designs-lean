module

public import OrdinaryDesigns.Transfer

@[expose] public section
namespace Designs.Residual
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t H D κ M J : ℕ} {g : Face n t → ℕ} {F X : Family n k}

/-- With the first list columns already exposed, every positive label
specifies a packing that would suffice to finish the decomposition. -/
def Prepared (J H D : ℕ) (g : Face n t → ℕ) (F X : Family n k) : Prop :=
  ∃ ι : Type, ∃ _ : Fintype ι, ∃ Q : ι → Family n k, ∃ π : ι → ℝ,
    TestLaw t J H D Q π ∧ ∀ i, 0 < π i → Fill g F (X ∪ Q i)

theorem Prepared.finish (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hp : 1 ≤ H) (hd : 2 ≤ D) (big : 2^(κ*(2*width H (M*2) D)) < n)
    (h : Prepared (cost κ t M) H D g F X) :
    Reliable t κ M (fun Y => Fill g F (X ∪ Y)) := by
  obtain ⟨ι,inst,Q,π,law,done⟩ := h
  apply (realise ht tp mp hp hd big law).mono
  rintro Y ⟨i,pos,sub⟩
  exact fill_mono (union_subset_union (Subset.refl X) sub) (done i pos)

theorem finish_prepared (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hp : 1 ≤ H) (hd : 2 ≤ D) (big : 2^κ < n)
    (scale : 2^((3*κ)*(2*width H (M*2*2) D)) < n)
    (first : Reliable t (3*κ) (M*2) (Prepared (cost (3*κ) t (M*2)) H D g F)) :
    Reliable t κ M (Fill g F) :=
  bind big first (fun _ hx => hx.finish ht tp (by omega) hp hd scale)
    (fun sub => fill_mono sub) mp

/-- The size of the small-test coefficient is prescribed before H and D.
The second list sample is not used in this intermediate problem. -/
def Preparation (k t κ M J : ℕ) : Prop :=
  ∃ C H D : ℕ, 1 ≤ C ∧ 1 ≤ H ∧ 2 ≤ D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ U : Family n t, C * delta (t-1) U ≤ n →
    ∀ g : Face n t → ℕ, (∀ e, g e ≤ 1) → (∀ e, e ∉ U → g e = 1) → Divisible k g →
    ∀ F : Family n k, C * delta t F ≤ B n k t →
      Reliable t κ M (Prepared J H D g F)

theorem solves_of_preparation (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (prep : Preparation k t (3*κ) (M*2) (cost (3*κ) t (M*2))) :
    Solves k t 1 κ M := by
  obtain ⟨C,H,D,c,h,d,n₀,ok⟩ := prep
  let N := 2^((3*κ)*(2*width H (M*2*2) D))
  refine ⟨C,c,n₀+2^κ+N+1,?_⟩
  intro n hn U u g le off div F f
  have top : n₀ + 2^κ + N < n := hn
  have l := lt_of_le_of_lt (Nat.le_add_right (n₀ + 2^κ) N) top
  apply finish_prepared ht tp mp h d (lt_of_le_of_lt (Nat.le_add_left _ _) l)
    (lt_of_le_of_lt (Nat.le_add_left _ _) top)
  exact ok n ((Nat.le_add_right _ _).trans l.le) U u g le off div F f

end
end Designs.Residual
