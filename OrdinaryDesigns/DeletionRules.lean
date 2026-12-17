module

public import OrdinaryDesigns.HighCharge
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

def lows (t : ℕ) (U : Finset (Site n)) := U.filter fun S => S.card < t

def damage (D : Family n t) (K : Site n → Family n t) (U : Finset (Site n)) :=
  D ∪ U.biUnion K

def upperDamage (D : Family n t) (K : Site n → Family n t) (U : Finset (Site n)) :=
  D ∪ (layer t U).biUnion fun e => K e.val

def charged (G : Family n t) (a : ℝ) (e : Face n t) : ℝ :=
  if e ∈ G then 1 else a

def active (G D : Family n t) (K : Site n → Family n t) (a γ : ℝ) (τ : ℕ → ℝ)
    (S : Site n) (U : Finset (Site n)) :=
  lowActive D K (charged G a) a τ S U ∨
  ∃ e : Face n t, e.val = S ∧ γ ≤ ∑ u ∈ G ∩ damage D K U, influence G a e u

theorem weights (G : Family n t) (ap : 0 < a) (al : a ≤ 1) (e : Face n t) :
    0 ≤ charged G a e ∧ charged G a e ≤ 1 := by
  unfold charged
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨ap.le,al⟩

theorem min_charge (al : a ≤ 1) (G : Family n t) (E : Family n t) :
    a * E.card ≤ mass (charged G a) E := by
  have l (e) (_ : e ∈ E) : a ≤ charged G a e := by unfold charged; split <;> first | assumption | exact le_rfl
  rw [mul_comm]
  simpa only [sum_const,nsmul_eq_mul,mass] using sum_le_sum l

theorem damaged_count (ap : 0 < a) (al : a ≤ 1) (G D : Family n t) :
    ((G ∩ D).card:ℝ) ≤ mass (charged G a) D := by
  have h (e) (m : e ∈ G ∩ D) : charged G a e = 1 := ite_eq_left (mem_inter.mp m).1
  have l := mono (fun e => (weights G ap al e).1) (inter_subset_right (s₁ := G) (s₂ := D))
  rwa [mass,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one] at l

theorem lows_mono (t : ℕ) (s : U ⊆ V) : lows t U ⊆ lows t V :=
  fun _ m => mem_filter.mpr ⟨s (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem damage_mono (D : Family n t) (K : Site n → Family n t) (s : U ⊆ V) :
    damage D K U ⊆ damage D K V :=
  union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left K s)

theorem History.max_size (h : History (active G D K a γ τ) U past) (m : S ∈ U) :
    S.card ≤ t := by
  rcases h.fired _ m with l|⟨e,rfl,_⟩
  · exact l.1.le
  exact e.property.le

theorem History.cover (h : History (active G D K a γ τ) U past) (s : V ⊆ U) :
    damage D K V ⊆ upperDamage D K U ∪ (lows t V).biUnion K := by
  intro e m
  rcases mem_union.mp m with d|d
  · exact mem_union_left _ (mem_union_left _ d)
  obtain ⟨S,j,i⟩ := mem_biUnion.mp d
  rcases (h.max_size (s j)).eq_or_lt with q|q
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨⟨S,q⟩,mem_filter.mpr ⟨mem_univ _,s j⟩,i⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨j,q⟩,i⟩)

end
end Designs.Prune
