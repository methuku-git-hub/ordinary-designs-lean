module

public import OrdinaryDesigns.Absorb
public import OrdinaryDesigns.Survival

@[expose] public section
namespace Designs.Residual
open Finset Extension
open scoped Classical
noncomputable section

variable {n k t J C : ℕ} {P R W : Family n t} {F X Q : Family n k} {g : Face n t → ℕ}


variable {G : Family n t} {Z : Family n k} {D Y : ℕ}

/-- A complex with at most n/D missing one-point extensions at each present
face. Points of the face itself count among the unavailable extensions. -/
def Dense (D : ℕ) (G : Family n t) : Prop :=
  ∃ X : Finset (Finset (Fin n)), ∅ ∈ X ∧
    (∀ U ∈ X, U.card ≤ t ∧ ∀ V ⊆ U, V ∈ X) ∧
    (∀ e : Face n t, e ∈ G ↔ e.val ∈ X) ∧
    ∀ U ∈ X, U.card < t →
      D * (univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ X).card ≤ n

/-- After the reserve, exceptional links and exceptional rows have been dealt
with, only the reserved rows R and a dense family of ordinary rows G remain. -/
def Pilot (D C : ℕ) (g : Face n t → ℕ) (F X : Family n k) : Prop :=
  ∃ R P G : Family n t, Absorbs R P F X ∧ Disjoint G R ∧ Dense D G ∧
    Partial g (loadOf (R ∪ G)) F X ∧ ∀ e ∈ G, Many C P F e

/-- Conditional on the exposed lists Z, W is the set of ordinary rows not
yet covered. A joint survival bound alone suffices for the final stage. -/
def Leftovers (Y : ℕ) (G : Family n t) (F Z : Family n k) : Prop :=
  ∃ ι : Type, ∃ _ : Fintype ι, ∃ U : ι → Family n t, ∃ π : ι → ℝ,
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ Survival Y U π ∧
    ∀ i, U i ⊆ G ∧ Partial (loadOf G) (loadOf (U i)) F Z

theorem Partial.keep (dj : Disjoint G R) (sub : W ⊆ G)
    (step : Partial (loadOf G) (loadOf W) F Z) :
    Partial (loadOf (R ∪ G)) (loadOf (R ∪ W)) F Z := by
  obtain ⟨B,clean,inc,ok⟩ := step
  refine ⟨B,clean,inc,?_⟩
  intro e
  have eq := ok e
  by_cases h : e ∈ R
  · have no : e ∉ G := disjoint_right.mp dj h
    have nw : e ∉ W := fun w => no (sub w)
    simp [loadOf,no,nw] at eq
    simp [loadOf,h,eq]
  simpa [loadOf,h] using eq

def demand (k t J C : ℕ) := 2^(3*(2*capacity k C^t)) * (2*(16*J*C))

theorem prepare_last (hk : t < k) (ht : 1 ≤ t) (hn : 2*k ≤ n) (hc : 1 ≤ C) (hj : 1 ≤ J)
    (big : 4*C ≤ n) (ha : capacity k C ≤ n)
    (one : ∀ e, g e ≤ 1) (div : Divisible k g)
    (reserve : Absorbs R P F X) (dj : Disjoint G R)
    (first : Partial g (loadOf (R ∪ G)) F X) (rich : ∀ e ∈ G, Many C P F e)
    (data : Leftovers (demand k t J C) G F Z) :
    Prepared J 1 2 g F (X ∪ Z) := by
  obtain ⟨ι,inst,U,π,pos,total,surv,steps⟩ := data
  obtain ⟨S,ρ,hρ,norm,bound,small⟩ := condition ht (by omega)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) hj) hc) pos total surv
  refine prepare hk hn hc hj big ha hρ norm bound
    (fun i => disjoint_of_subset_right reserve.sub (disjoint_of_subset_left (steps i.val).1 dj)) small
    (fun i e he => rich e ((steps i.val).1 he)) ?_
  intro i Q ext
  have part := (steps i.val).2.keep dj (steps i.val).1
  have reserve' : Absorbs R P F (X ∪ Z) :=
    ⟨reserve.sub,fun U h d => fill_mono subset_union_left (reserve.fill U h d)⟩
  have part' : Partial (loadOf (R ∪ G)) (loadOf (R ∪ U i.val)) F (X ∪ Z) := by
    obtain ⟨B,clean,inc,ok⟩ := part
    exact ⟨B,clean,inc.trans subset_union_right,ok⟩
  have done := absorb hk.le (fun e => by unfold loadOf; split <;> omega)
    (first.divisible div) reserve' (disjoint_of_subset_left (steps i.val).1 dj) part' ext
  exact fill_mono (union_subset (subset_trans subset_union_left subset_union_left) (Subset.refl _))
    (first.combine hk.le one done)

end
end Designs.Residual
