module

public import OrdinaryDesigns.TestCharges
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

variable {P : α → Probe n k t} {box : Site n → α → Site n}

theorem Bounds.law (h : Bounds μ P box G A b a δ M) (cnt : Counts G b a δ)
    (ap : 0 < a) (dp : 0 < δ) (dl : δ ≤ 1) (mp : 0 < M) (np : 0 < n) (hn : b ≤ n)
    (ht : t ≤ k) (inc : A ⊆ G) (good : ∀ u ∈ A, Supply A b a δ u)
    (p : 0 < c) (tiny : 2*major b M*δ ≤ 1/4) (small : 4*c*major b M ≤ 1) :
    Probe.Law μ.support P μ.p A a (2*c*(2*scale n k t t a)) (4*major b M) := by
  refine ⟨μ.positive,μ.norm,?_,?_,?_⟩
  · intro u m
    exact (h.expense cnt ap dl mp np hn (inc m)).trans_eq (by ring)
  · intro u m
    exact (h.failed cnt ap dp dl mp np hn inc m (good _ m)).trans tiny
  intro B m
  apply le_trans _ small
  rw [show 2*c*(2*scale n k t t a) = 4*c*scale n k t t a by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.search_cost cnt ap dl mp np hn ht inc m) (by positivity)

def LocalTests (k t b : ℕ) (M : ℝ) :=
  ∀ a δ : ℝ, 0 < a → a ≤ 1 → 0 < δ → δ ≤ 1/2 → ∀ᶠ n : ℕ in atTop,
    ∀ G : Family n t, Counts G b a δ → ∀ A ⊆ G,
    ∃ (α : Type) (μ : Law α) (P : α → Probe n k t) (box : Site n → α → Site n),
      Bounds μ P box G A b a δ M

theorem projections (ht : t ≤ k) (kb : k ≤ b) (mp : 0 < M)
    (tests : LocalTests k t b M) : Projections k t := by
  let B := major b M
  have bp : 0 < B := major_pos b mp
  let δ := min (1/2) ((1/4)/(2*B))
  have dp : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ 1/2 := min_le_left _ _
  have tiny : 2*B*δ ≤ 1/4 := (le_div_iff₀' (by positivity : 0 < 2*B)).mp (min_le_right _ _)
  have fp : (0:ℝ) < (k-t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let c := min 1 (min (1/(4*B)) (1/(4*(k-t).factorial)))
  have cp : 0 < c := by unfold c; positivity
  have small : 4*c*B ≤ 1 := by
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 4*B)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have fc : 4*c*(k-t).factorial ≤ 1 := by
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : (0:ℝ) < 4*(k-t).factorial)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,δ,4*B,c,kb,dp,dl,by positivity,cp,min_le_left _ _,fc,?_⟩
  intro a ap al
  filter_upwards [tests a δ ap al dp dl,eventually_gt_atTop 0,eventually_ge_atTop b]
    with n test np hn
  intro G count A inc good
  obtain ⟨α,μ,P,box,h⟩ := test _ count A inc
  exact ⟨α,μ.support,P,μ.p,h.law count ap dp (by linarith) mp np hn ht inc good cp tiny small⟩

end
end Designs.Testing
