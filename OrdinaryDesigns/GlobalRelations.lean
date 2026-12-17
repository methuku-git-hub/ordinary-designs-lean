module

public import OrdinaryDesigns.LiftChecks
public import OrdinaryDesigns.AnchorRecovery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

variable {z y : Finset (Fin n) → ZMod M} {S : Finset (Fin n)}
  {C : ℝ}

structure Partitioned (tiles : Finset (Family n t)) (A : Family n t) : Prop where
  sep : SeparateTiles tiles
  cover : ∀ e ∈ A, ∃ T ∈ tiles, e ∈ T

theorem Partitioned.div (part : Partitioned tiles A) (sub : V ⊆ A)
    (h : Tilewise k tiles V) : Divisible k (loadOf V) := by
  apply Link.dvd_iff.mpr
  intro j lt U
  let xs := fun T => (V ∩ T).filter fun e => U.val ⊆ e.val
  have eq : (V.filter fun e => U.val ⊆ e.val) = tiles.biUnion xs := by
    ext e
    constructor
    · intro m
      obtain ⟨i,b⟩ := mem_filter.mp m
      obtain ⟨T,u,v⟩ := part.cover _ (sub i)
      exact mem_biUnion.mpr ⟨T,u,mem_filter.mpr ⟨mem_inter.mpr ⟨i,v⟩,b⟩⟩
    intro m
    obtain ⟨T,_,u⟩ := mem_biUnion.mp m
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
  have dj : Set.PairwiseDisjoint ↑tiles xs := by
    intro T a B b ne
    exact (part.sep T a B b ne).mono
      ((filter_subset _ _).trans inter_subset_right) ((filter_subset _ _).trans inter_subset_right)
  rw [degree,eq,card_biUnion dj]
  exact dvd_sum fun T m => Link.dvd_iff.mp (h T m) j lt U

def Killed (k t : ℕ) (z : Finset (Fin n) → ZMod M) :=
  ∀ S ∈ lower n t, (Designs.L k t S.card : ZMod M) * z S = 0

def term (A : Family n t) (z : Finset (Fin n) → ZMod M) (S : Finset (Fin n)) :
    Word n t M := fun e => if e ∈ A ∧ S ⊆ e.val then z S else 0

def relation (A : Family n t) (z : Finset (Fin n) → ZMod M) : Word n t M :=
  ∑ S ∈ lower n t, term A z S

omit [NeZero M] in
theorem Killed.pair (kill : Killed k t z) (s : S ∈ lower n t)
    (sub : V ⊆ A) (div : Divisible k (loadOf V)) : pair (term A z S) V = 0 := by
  have eq : V.filter (fun e => e ∈ A ∧ S ⊆ e.val) = V.filter (fun e => S ⊆ e.val) := by
    ext e
    by_cases m : e ∈ V
    · simp [m,sub m]
    simp [m]
  rw [Fourier.pair]
  simp only [term,← sum_filter,eq,sum_const,nsmul_eq_mul]
  change (degree V S : ZMod M) * z S = 0
  obtain ⟨p,h⟩ := Link.dvd_iff.mp div _ (mem_filter.mp s).2 (⟨S,rfl⟩ : Face n S.card)
  change degree V S = Designs.L k t S.card * p at h
  rw [h,Nat.cast_mul,mul_right_comm,kill _ s,zero_mul]

theorem Killed.global (kill : Killed k t z) (s : S ∈ lower n t)
    (part : Partitioned tiles A) : term A z S ∈ globalChecks M k tiles A := by
  refine mem_filter.mpr ⟨mem_code.mpr ⟨fun e h => by simp [term,h],?_⟩,fun _ =>
    kill.pair s⟩
  exact fun _ sub h => kill.pair s sub (part.div sub h)

theorem Killed.relation (kill : Killed k t z) (part : Partitioned tiles A) :
    Fourier.relation A z ∈ globalChecks M k tiles A :=
  sum_global _ _ fun _ m => kill.global m part

omit [NeZero M] in
theorem relation_at (z : Finset (Fin n) → ZMod M) {e : Face n t} (m : e ∈ A) :
    relation A z e = ∑ S ∈ e.val.powerset.erase e.val, z S := by
  have eq : (lower n t).filter (fun S => S ⊆ e.val) = e.val.powerset.erase e.val := by
    ext S
    simp only [lower,mem_filter,mem_univ,true_and,mem_erase,mem_powerset]
    refine ⟨fun p => ⟨fun a => p.1.ne (by rw [a,e.property]),p.2⟩,?_⟩
    exact fun p => ⟨lt_of_not_ge fun b => p.1
      (eq_of_subset_of_card_le p.2 (e.property.le.trans b)),p.2⟩
  simp only [relation,Finset.sum_apply,term,m,true_and,← sum_filter,eq]

end
end Designs.Fourier
