module

public import OrdinaryDesigns.RelativeCounts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

def prediction (n : ℕ) (P : Finset (Finset ι)) (V U : Finset ι) (a r : ℝ) :=
  (r*n)^(V.card-U.card)*a^(req P V U).card

theorem prediction_step (sub : U ⊆ V) (hx : x ∉ V) (r : ℝ) :
    prediction n P (insert x V) U a r =
      prediction n P V U a r * (r*a^(link P V x).card*n) := by
  have le := card_le_card sub
  rw [prediction,prediction,card_insert_of_notMem hx,step_count sub,
    show V.card+1-U.card = V.card-U.card+1 by omega,pow_succ,pow_add]
  ring

variable [Fintype ι]

theorem count_step (h : OneStep G b a ε) (size : ∀ E ∈ P, E.card = t)
    (bv : V.card ≤ b) (sub : U ⊆ V) (hx : x ∉ V) (z : ι → Fin n) :
    (placements G P V U z).card * ((1-ε)*a^(link P V x).card*n) ≤
      (placements G P (insert x V) U z).card ∧
    ((placements G P (insert x V) U z).card:ℝ) ≤
      (placements G P V U z).card * ((1+ε)*a^(link P V x).card*n) := by
  rw [placements_step hx sub,Nat.cast_sum]
  have c (f) (m : f ∈ placements G P V U z) :=
    h.at_vertex size bv (mem_placements.mp m).1 x
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m => (c f m).1)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun f m => (c f m).2)

theorem count_patterns (h : OneStep G b a ε) (ap : 0 < a) (ep : 0 < ε) (el : ε ≤ 1)
    (size : ∀ E ∈ P, E.card = t) (hz : Set.InjOn z ↑U) (sub : U ⊆ V) (bv : V.card ≤ b) :
    prediction n P V U a (1-ε) ≤ (placements G P V U z).card ∧
    ((placements G P V U z).card:ℝ) ≤ prediction n P V U a (1+ε) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases eq : U = V
    · subst V
      have e : req P U U = ∅ := by ext j; simp [req]
      simp [prediction,e,placements_root hz]
    obtain ⟨x,m,no⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have inc := subset_erase.mpr ⟨sub,no⟩
    have bound := (card_le_card (erase_subset x V)).trans bv
    obtain ⟨l,u⟩ := ih _ (erase_ssubset m) inc bound
    have out := notMem_erase x V
    obtain ⟨l',u'⟩ := count_step h size bound inc out z
    have sign : 0 ≤ 1-ε := sub_nonneg.mpr el
    have c := And.intro ((mul_le_mul_of_nonneg_right l
      (by positivity : 0 ≤ (1-ε)*a^(link P (V.erase x) x).card*n)).trans l')
      (u'.trans (mul_le_mul_of_nonneg_right u (by positivity)))
    rwa [← prediction_step inc out,← prediction_step inc out,insert_erase m] at c

end
end Designs.Pattern
