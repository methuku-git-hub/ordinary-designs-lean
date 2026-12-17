module

public import OrdinaryDesigns.Score
public import OrdinaryDesigns.SubsetInversion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

/-- The subgroup of the local checks which vanish on every globally
divisible subset of the host. -/
def globalChecks (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t) :=
  (code M k tiles A).filter fun f =>
    ∀ W ⊆ A, Divisible k (loadOf W) → pair f W = 0

theorem global_zero : (0 : Word n t M) ∈ globalChecks M k tiles A :=
  mem_filter.mpr ⟨mem_code.mpr valid_zero,fun _ _ _ => by simp [pair]⟩

theorem global_add (a : f ∈ globalChecks M k tiles A) (b : g ∈ globalChecks M k tiles A) :
    f+g ∈ globalChecks M k tiles A := by
  obtain ⟨p,h⟩ := mem_filter.mp a
  obtain ⟨q,i⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨mem_code.mpr ((mem_code.mp p).add (mem_code.mp q)),?_⟩
  intro W s d
  rw [pair_add,h W s d,i W s d,zero_add]

theorem global_neg (a : f ∈ globalChecks M k tiles A) :
    -f ∈ globalChecks M k tiles A := by
  obtain ⟨p,h⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨mem_code.mpr (mem_code.mp p).neg,?_⟩
  intro W s d
  simpa [pair] using h W s d

theorem single_div (B : Face n k) : Divisible k (loadOf (covered t {B})) := by
  refine fill_div (F := ∅) (X := {B}) ⟨{B},by simp,Subset.refl _,?_⟩
  intro e
  by_cases h : e.val ⊆ B.val <;> simp [loadOf,Thin.cover_mem,degree,filter_singleton,h]

theorem coeff_global (s : V ⊆ A) (div : Divisible k (loadOf V)) (sub : covered t Q ⊆ A)
    (a : g ∈ globalChecks M k tiles A) (f : Word n t M) :
    coeff V Q (f+g) = coeff V Q f := by
  have h := (mem_filter.mp a).2
  rw [coeff,coeff,pair_add,h _ s div,add_zero]
  congr 1
  apply prod_congr rfl
  intro B hb
  rw [pair_add,h _ ((trace_sub (singleton_subset_iff.mpr hb)).trans sub) (single_div B),add_zero]

def reps (M k : ℕ) [NeZero M] (tiles : Finset (Family n t)) (A : Family n t) :=
  (code M k tiles A).filter (Canonical (globalChecks M k tiles A))

theorem decompose (a : f ∈ code M k tiles A) :
    ∃ u ∈ reps M k tiles A, ∃ g ∈ globalChecks M k tiles A, u + g = f := by
  obtain ⟨g,hg,min⟩ := exists_min_image (globalChecks M k tiles A) (fun g => score (f+g))
    ⟨_,global_zero⟩
  refine ⟨f+g,mem_filter.mpr ⟨mem_code.mpr ((mem_code.mp a).add
    (mem_code.mp (mem_filter.mp hg).1)),?_⟩,-g,global_neg hg,add_neg_cancel_right _ _⟩
  intro u hu
  rw [add_assoc]
  exact min _ (global_add hg hu)

theorem unique (a : f ∈ reps M k tiles A) (b : g ∈ reps M k tiles A)
    (h : u ∈ globalChecks M k tiles A) (e : f+u = g) : f = g := by
  apply score_inj
  have x := (mem_filter.mp a).2 _ h
  have y := (mem_filter.mp b).2 _ (global_neg h)
  rw [e] at x
  rw [← e,add_neg_cancel_right,e] at y
  exact le_antisymm x y

end
end Designs.Fourier
