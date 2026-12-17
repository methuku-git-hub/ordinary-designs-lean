module

public import OrdinaryDesigns.ReserveStep

@[expose] public section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section

variable {n k t J C : ℕ} {P R W : Family n t} {F X Q : Family n k} {g : Face n t → ℕ}


variable {κ M : ℕ}

/-- The part of the partial packing lemma used for higher strength.
The density tolerance must be fixed before the survival parameter. -/
def Nibble (k t κ M : ℕ) : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ Y : ℕ, 1 ≤ Y → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Family n t, Dense D G →
    ∀ F : Family n k, D * delta t F ≤ B n k t →
      Reliable t κ M (Leftovers Y G F)

/-- The task before partial packing, including treatment of the exceptional
faces of a reserve. The supply constant C may depend on the desired density. -/
def ReserveLinks (k t κ M : ℕ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ U : Family n t, A * delta (t-1) U ≤ n →
    ∀ g : Face n t → ℕ, (∀ e, g e ≤ 1) → (∀ e, e ∉ U → g e = 1) → Divisible k g →
    ∀ F : Family n k, A * delta t F ≤ B n k t →
      Reliable t κ M (Pilot D C g F)

theorem Prepared.mono {H D : ℕ} {Z : Family n k}
    (sub : X ⊆ Z) (h : Prepared J H D g F X) : Prepared J H D g F Z := by
  obtain ⟨ι,inst,Q,π,law,done⟩ := h
  exact ⟨ι,inst,Q,π,law,fun i hi => fill_mono (union_subset_union sub (Subset.refl _)) (done i hi)⟩

theorem prepare_of_reserve (hk : t < k) (ht : 1 ≤ t) (hm : 1 ≤ M) (hj : 1 ≤ J)
    (pilot : ReserveLinks k t (3*κ) (M*2)) (partialLaw : Nibble k t (3*κ) (M*2)) :
    Preparation k t κ M J := by
  obtain ⟨D,hD,partialLaw⟩ := partialLaw
  obtain ⟨A,C,hA,hC,n₁,get⟩ := pilot D hD
  have pos : 1 ≤ demand k t J C :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos (by decide) hj) hC))
  obtain ⟨n₂,run⟩ := partialLaw _ pos
  refine ⟨A+D,1,2,by omega,le_rfl,le_rfl,n₁+n₂+2*k+4*C+capacity k C+2^κ+1,?_⟩
  intro n hn U hu g le off div F hf
  have p : 0 ≤ 2^κ := Nat.zero_le _
  have a := get n (by omega) U ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hu)
    g le off div F ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hf)
  apply bind (by omega) a _ (fun h => Prepared.mono h) hm
  rintro X ⟨R,P,G,res,dj,dense,first,rich⟩
  have b := run n (by omega) G dense F
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hf)
  exact b.mono (fun Z data => prepare_last hk ht (by omega) hC hj (by omega) (by omega)
    le div res dj first rich data)

/-- The one-copy result with just the two structural inputs. No additional
final-sample, extension or absorption assumptions are required. -/
theorem higher (hk : t < k) (ht : 1 ≤ t) (hm : 1 ≤ M)
    (pilot : ReserveLinks k t (3*(3*κ)) (M*2*2)) (partialLaw : Nibble k t (3*(3*κ)) (M*2*2)) :
    Solves k t 1 κ M :=
  solves_of_preparation hk.le ht hm
    (prepare_of_reserve hk ht (by omega) (Sampling.cost_pos _ _ _) pilot partialLaw)

end
end Designs.Residual
