module

public import OrdinaryDesigns.LargeDetection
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

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

variable {kept : Finset (Family n t)}

structure Retains (tiles kept : Finset (Family n t)) (A V : Family n t) : Prop where
  kept_sub : kept ⊆ tiles
  sub : V ⊆ A
  inc : ∀ T ∈ kept, T ⊆ V
  outside : ∀ T ∈ tiles, T ∉ kept → Disjoint V T

omit [NeZero M] in
theorem pair_cut (s : W ⊆ V) (f : Word n t M) : pair (cut f V) W = pair f W :=
  sum_congr rfl fun e m => by simp [cut,s m]

theorem Retains.restrict (a : Retains tiles kept A V) (mem : g ∈ globalChecks M k tiles A) :
    cut g V ∈ globalChecks M k kept V := by
  obtain ⟨h,f⟩ := mem_filter.mp mem
  refine mem_filter.mpr ⟨mem_code.mpr ⟨fun e out => by simp [cut,out],?_⟩,?_⟩
  · intro W s q
    rw [pair_cut s]
    apply (mem_code.mp h).2 _ (s.trans a.sub)
    intro T m
    by_cases i : T ∈ kept
    · exact q T i
    rw [disjoint_iff_inter_eq_empty.mp ((a.outside T m i).mono_left s)]
    intro j _ U
    simp [loadOf]
  intro W s q
  rw [pair_cut s]
  exact f W (s.trans a.sub) q

theorem Retains.extend (a : Retains tiles kept A V) (mem : f ∈ code M k kept V) :
    f ∈ code M k tiles A := by
  have h := mem_code.mp mem
  refine mem_code.mpr ⟨fun e out => h.1 _ (fun m => out (a.sub m)),?_⟩
  intro W _ q
  have z : pair f (W ∩ V) = 0 := by
    apply h.2 _ inter_subset_right
    intro T m
    rw [inter_assoc,inter_eq_right.mpr (a.inc T m)]
    exact q _ (a.kept_sub m)
  rw [← z]
  exact (sum_subset inter_subset_left fun e m out => h.1 _ (fun v => out
    (mem_inter.mpr ⟨m,v⟩))).symm

/-- Our tie rule is additive on disjoint supports. Zero extension therefore
preserves the chosen representative, including its tie rule. -/
theorem Retains.rep (a : Retains tiles kept A V) (mem : f ∈ reps M k kept V) :
    f ∈ reps M k tiles A := by
  obtain ⟨h,c⟩ := mem_filter.mp mem
  refine mem_filter.mpr ⟨a.extend h,?_⟩
  intro g m
  apply le_trans (c _ (a.restrict m))
  have zero (e) (out : e ∉ V) : (f + cut g V) e = 0 := by
    simp [cut,out,(mem_code.mp h).1 e out]
  have dis : Disjoint (supp (f+cut g V)) (supp (g-cut g V)) := by
    apply disjoint_left.mpr
    intro e x y
    by_cases b : e ∈ V
    · exact mem_supp.mp y (by simp [cut,b])
    exact mem_supp.mp x (zero _ b)
  have eq : (f+cut g V)+(g-cut g V) = f+g := by
    rw [add_assoc,add_comm (cut g V),sub_add_cancel]
  rw [← eq,score_add dis]
  exact Nat.le_add_right _ _

omit [NeZero M] in
theorem Retains.linked (a : Retains tiles kept A V) (suppsub : W ⊆ V)
    (q : Q ⊆ K) (conn : Linked tiles Q W) : Linked kept K W := by
  refine ⟨conn.1,?_⟩
  intro B C eq apart
  apply conn.2 _ _ eq
  refine ⟨apart.1,?_,fun T h => apart.2.2 T (q h)⟩
  intro T m
  by_cases i : T ∈ kept
  · exact apart.2.1 _ i
  exact Or.inl ((a.outside _ m i).mono_left
    ((show B ⊆ W by rw [← eq]; exact subset_union_left).trans suppsub))

end
end Designs.Fourier
