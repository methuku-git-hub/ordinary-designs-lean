module

public import OrdinaryDesigns.StarClosure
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

/-- D contains all removed reference rows. B e is the portion already
removed just before choosing e. The family E can include off-sample roots. -/
structure HighRun (G E D : Family n t) (B : Face n t → Family n t)
    (a γ ρ : ℝ) : Prop where
  sub : D ⊆ G
  chain : Nested E B
  inc : ∀ e ∈ E, B e ⊆ D
  trigger : ∀ e ∈ E, γ ≤ ∑ u ∈ B e, influence G a e u
  priority : ∀ e ∈ E, ∀ I ⊂ e.val, (degree (B e) I:ℝ) ≤ ρ*reference t a I

def column (B : Face n t → Family n t) (E : Family n t) (I : Site n) :=
  (starRows E I).biUnion fun e => starRows (B e) I

theorem HighRun.column_sub (h : HighRun G E D B a γ ρ) (I : Site n) :
    column B E I ⊆ starRows D I := by
  intro u m
  obtain ⟨e,l,j⟩ := mem_biUnion.mp m
  exact star_incl (h.inc _ (mem_filter.mp l).1) I j

theorem HighRun.column_bound (h : HighRun G E D B a γ ρ) (ap : 0 < a)
    (p : 0 < ρ) (l : I.card < t) :
    ((column B E I).card:ℝ) ≤ ρ*reference t a I := by
  rcases (starRows E I).eq_empty_or_nonempty with q|ne
  · simp [column,q]
    unfold reference; positivity
  obtain ⟨e,m,j⟩ := h.chain.latest (filter_subset _ _) ne
  have inc : column B E I ⊆ starRows (B e) I := by
    intro u y
    obtain ⟨f,h,s⟩ := mem_biUnion.mp y
    exact star_incl (j f h) _ s
  obtain ⟨k,d⟩ := mem_filter.mp m
  have lt := Finset.ssubset_iff_subset_ne.mpr ⟨d,fun eq => l.ne (eq ▸ e.property)⟩
  exact (Nat.cast_le.mpr (card_le_card inc)).trans (h.priority e k I lt)

theorem HighRun.row_sum (h : HighRun G E D B a γ ρ) (ap : 0 < a)
    (m : e ∈ E) :
    γ ≤ ∑ I ∈ lower n t, if I ⊆ e.val then ∑ u ∈ column B E I, share G a I e u else 0 := by
  apply (h.trigger _ m).trans
  simp_rw [← share_sum G a e]
  rw [sum_comm]
  apply sum_le_sum
  intro I _
  by_cases j : I ⊆ e.val
  · rw [ite_eq_left j]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show starRows (B e) I ⊆ column B E I from fun u i =>
        mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨m,j⟩,i⟩) (fun u _ _ => share_nn ap _ _ _))
    rw [starRows,sum_filter]
    exact sum_le_sum fun u _ => by
      split
      · exact le_rfl
      next no =>
        rw [share,ite_eq_right (show e.val ∩ u.val ≠ I from fun eq => no (eq ▸ inter_subset_right))]
  rw [ite_eq_right j]
  exact (sum_eq_zero fun u _ => by
    rw [share,ite_eq_right (show e.val ∩ u.val ≠ I from fun eq => j (eq ▸ inter_subset_left))]).le

end
end Designs.Prune
