module

public import OrdinaryDesigns.CostOfChoice
public import OrdinaryDesigns.PatternPruning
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

open Trials Signed
variable {m d : ℕ} {R : Finset (Fin m)} {X Y : Finset (Fin m ↪ Fin n)}
  {f g : Fin m ↪ Fin n}

variable {N b' : ℕ} {δ x y q ν C₀ Λ : ℝ}

structure Tolerances (t b N : ℕ) (ε δ γ x : ℝ) : Prop where
  dp : 0 < δ
  dl : δ ≤ 1/2
  gp : 0 < γ
  xp : 0 < x
  loss : δ + lossConstant b * γ ≤ ε
  layers : N * starPrice t * x ≤ 1
  stars : 4*t.factorial*x ≤ 1

theorem tolerances (t b : ℕ) (np : 1 ≤ N) (ep : 0 < ε) :
    ∃ δ γ x : ℝ, Tolerances t b N ε δ γ x := by
  have p := lossConstant_pos b
  have q := starPrice_pos t
  have f : (0:ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have n : 0 < N := np
  let x := min (1/(N*starPrice t)) (1/(4*t.factorial))
  refine ⟨min (ε/2) (1/2),ε/2/lossConstant b,x,by positivity,min_le_right _ _,
    by positivity,by unfold x; positivity,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ p.ne']
    exact (add_le_add (min_le_left _ _) le_rfl).trans_eq (add_halves _)
  · exact (le_div_iff₀' (by positivity : 0 < N*starPrice t)).mp (min_le_left _ _)
  exact (le_div_iff₀' (by positivity : (0:ℝ) < 4*t.factorial)).mp (min_le_right _ _)

def ClosureAt (G : Family n t) (a Λ C₀ : ℝ) :=
  ∀ A ⊆ G, StarBound A a → Thick A a (4*t.factorial) → Closed A a (3*Λ) C₀

theorem survivors_good (setup : Tolerances t b N ε δ γ x)
    (tp : 1 ≤ t) (tb : t ≤ b) (sb : b' ≤ b) (bn : b ≤ n)
    (ap : 0 < a) (al : a ≤ 1) (cnt : Counts G b a δ) (cl : ClosureAt G a Λ C₀)
    (heavy : Heavy G D U a) (light : Light G D U a x)
    (live : ∀ e ∈ G \ D, Live U e.val) (budget : 2*t.factorial*mass (charged G a) D < a*n^t)
    (roots : ∀ e : Face n t, Live U e.val → ∑ u ∈ G \ (G \ D), influence G a e u ≤ γ) :
    Retained N b' a ε Λ C₀ (G \ D) := by
  have np := tp.trans (tb.trans bn)
  have dl := setup.dl.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have per (e : Face n t) (h : Live U e.val) : Supply (G \ D) b' a ε e := by
    have low := (add_le_add le_rfl (mul_le_mul_of_nonneg_left (roots e h)
      (lossConstant_pos b).le)).trans setup.loss
    intro ι _ _ P U V z size inj e sub le
    exact cnt.supply ap al dl bn np low size inj e sub (le.trans sb)
  obtain ⟨s,d⟩ := heavy.exceptional light ap al np setup.layers tp budget
  exact ⟨cl _ sdiff_subset (cnt.upper_star sdiff_subset tb (tb.trans bn) dl ap)
      (light.thick cnt setup.dl tb bn ap al setup.stars live),
    fun e m => per e (live e m),_,_,s,d,fun e l z => per e ((live_row e U).mpr ⟨l,z⟩)⟩

end
end Designs.Prune
