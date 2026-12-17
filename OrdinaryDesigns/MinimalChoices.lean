module

public import OrdinaryDesigns.ChoiceCosts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

open Link Reserve

def minimal (U : Finset (Site n)) := U.filter fun S => ∀ I ⊂ S, Live U I

theorem min_subset : minimal U ⊆ U := filter_subset _ _

theorem live_min (S : Site n) (U : Finset (Site n)) : Live (minimal U) S ↔ Live U S := by
  constructor
  · intro h I i l
    let F := U.filter fun T => T ⊆ S
    have m : I ∈ F := mem_filter.mpr ⟨i,l⟩
    obtain ⟨T,j,min⟩ := exists_min_image F card ⟨I,m⟩
    obtain ⟨q,d⟩ := mem_filter.mp j
    apply h T _ d
    apply mem_filter.mpr
    refine ⟨q,?_⟩
    intro Y s J u k
    have b : J ⊆ S := k.trans ((Finset.ssubset_iff_subset_ne.mp s).1.trans d)
    exact ((card_le_card k).trans_lt (card_lt_card s)).not_ge
      (min J (mem_filter.mpr ⟨u,b⟩))
  exact fun h T j => h T (min_subset j)

theorem live_row (e : Face n t) (U : Finset (Site n)) :
    Live U e.val ↔ Live (lows t (minimal U)) e.val ∧ e ∉ layer t (minimal U) := by
  rw [← live_min]
  constructor
  · intro h
    exact ⟨fun S m => h S (mem_filter.mp m).1,fun j =>
      h _ (mem_filter.mp j).2 (Subset.refl _)⟩
  rintro ⟨h,j⟩ S m i
  rcases ((card_le_card i).trans_eq e.property).eq_or_lt with eq|l
  · have q := eq_of_subset_of_card_le i (e.property.trans eq.symm).le
    exact j (mem_filter.mpr ⟨mem_univ _,q ▸ m⟩)
  exact h S (mem_filter.mpr ⟨m,l⟩) i

theorem min_root {j : ℕ} (I : Face n (j-1)) (jp : 1 ≤ j)
    (m : (starRows (layer j (minimal U)) I.val).Nonempty) : Live U I.val := by
  obtain ⟨S,l⟩ := m
  obtain ⟨u,i⟩ := mem_filter.mp l
  have lt : I.val.card < S.val.card := by rw [I.property,S.property]; omega
  exact (mem_filter.mp (mem_filter.mp u).2).2 _ (Finset.ssubset_iff_subset_ne.mpr
    ⟨i,fun eq => lt.ne (congrArg card eq)⟩)

theorem layer_lows (U : Finset (Site n)) (l : s < t) :
    layer s (lows t U) = layer s U := by
  ext e
  simp [layer,lows,e.property,l]

def Light (G D : Family n t) (U : Finset (Site n)) (a ε : ℝ) :=
  ∀ I : Site n, I.card < t → Live U I →
    mass (charged G a) (starRows D I) ≤ ε * reference t a I

def Heavy (G D : Family n t) (U : Finset (Site n)) (a : ℝ) :=
  ∀ S ∈ U, reference t a S ≤ 2*t.factorial * mass (charged G a) (starRows D S)

end
end Designs.Prune
