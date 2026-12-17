module

public import OrdinaryDesigns.ChoiceHistory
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

open Link

def lowActive (D : Family n t) (K : Site n → Family n t) (w : Face n t → ℝ)
    (a : ℝ) (τ : ℕ → ℝ) (S : Site n) (U : Finset (Site n)) :=
  S.card < t ∧ τ S.card * reference t a S ≤ mass w (starRows (D ∪ U.biUnion K) S)

theorem History.low (h : History (lowActive D K w a τ) U past) (p : ∀ e, 0 ≤ w e) :
    LowRun U past D K w a τ := by
  refine ⟨fun S m => mem_filter.mpr ⟨mem_univ _,(h.fired _ m).1⟩,h.chain,h.inc,
    h.live,fun S m => (h.fired _ m).2,?_⟩
  intro S m I i
  apply (mono p (star_incl (subset_union_right (s₁ := D)) I)).trans
  exact le_of_not_ge fun g => h.first _ m I i
    ⟨(card_lt_card i).trans (h.fired _ m).1,g⟩

theorem mass_unit (D : Family n t) : mass (fun _ => (1:ℝ)) D = D.card := by
  simp [mass]

theorem star_degree (D : Family n t) (S : Site n) : (starRows D S).card = degree D S := rfl

theorem double_star (A : Family n t) (S T : Site n) :
    starRows (starRows A T) S = starRows A (S ∪ T) := by
  ext e
  simp only [starRows,mem_filter,union_subset_iff]
  tauto

theorem star_inter (D A : Family n t) (s : D ⊆ A) (S : Site n) :
    starRows D S = starRows A S ∩ D := by
  ext e
  simp only [starRows,mem_filter,mem_inter]
  exact ⟨fun h => ⟨⟨s h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem union_stars (A : Family n t) (U : Finset (Site n)) :
    U.biUnion (starRows A) ⊆ A := by
  intro e m
  obtain ⟨_,_,u⟩ := mem_biUnion.mp m
  exact (mem_filter.mp u).1

def Thick (A : Family n t) (a C : ℝ) :=
  ∀ S ∈ lower n t, (starRows A S).Nonempty → reference t a S ≤ C*degree A S

theorem LowRun.active_star (h : LowRun U past D (starRows A) (fun _ => 1) a τ)
    (ap : 0 < a) (np : 1 ≤ n) (tp : ∀ j, 0 < τ j) (d : D ⊆ A)
    (m : S ∈ U) : (starRows A S).Nonempty := by
  have g := h.trigger S m
  rw [mass_unit] at g
  have l := Nat.cast_pos.mp ((mul_pos (tp _) (ref_pos ap np _ _)).trans_le g)
  exact (card_pos.mp l).mono (star_incl (union_subset d (union_stars _ _)) _)

theorem Stopped.light (h : Stopped (lowActive D (starRows A) (fun _ => 1) a τ) U)
    (ap : 0 < a) (lp : 0 < L) (ts : ∀ j, τ j ≤ 1/(4*L)) (d : D ⊆ A) :
    LightOutside (lower n t) (starRows A) (reference t a) L D (U.biUnion (starRows A)) := by
  intro S j
  by_cases l : Live U S
  · right
    have g : mass (fun _ => (1:ℝ)) (starRows (D ∪ U.biUnion (starRows A)) S) <
        τ S.card * reference t a S :=
      lt_of_not_ge fun a => h S l ⟨(mem_filter.mp j).2,a⟩
    rw [mass_unit,star_inter _ _ (union_subset d (union_stars _ _))] at g
    have q : 0 ≤ reference t a S := by unfold reference; positivity
    apply (le_div_iff₀' (by positivity : 0 < 4*L)).mp
    exact g.le.trans ((mul_le_mul_of_nonneg_right (ts _) q).trans_eq (by ring))
  left
  unfold Live at l
  push Not at l
  obtain ⟨T,m,i⟩ := l
  intro e y
  obtain ⟨r,s⟩ := mem_filter.mp y
  exact mem_biUnion.mpr ⟨T,m,mem_filter.mpr ⟨r,i.trans s⟩⟩

end
end Designs.Prune
