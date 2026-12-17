module

public import OrdinaryDesigns.TestPointwise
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

variable {i : Pick n t} {F : Face n t → Site n} {y : Face n t}

variable {r : Face n (2*t)} {P : Pick n t → Prop} {D : ℝ} {q : ℕ}

theorem Setup.bounds (h : Setup G k (width k t) a δ)
    (al : a ≤ 1) (dp : 0 < δ) (large : 1 ≤ a^(maxPower (width k t))*δ*(n:ℝ))
    (inc : A ⊆ G) :
    Bounds h.draw (probe k) finish G A (width k t) a δ (constant (width k t)) where
  size _ s _ m := (h.valid m).size s
  reaches _ s _ m _ q := (h.valid m).reach s q
  search _ _ _ := rfl
  lower S s X x := by
    apply h.any_set al dp large s.le x
    intro y m
    exact False.elim (s.not_ge (y.property.ge.trans (card_le_card (mem_filter.mp m).2)))
  row e m X x := by
    simpa only [e.property] using h.any_set al dp large e.property.le x (tile_single (inc m))
  failure _ m _ x := h.bad_set al dp large inc m x

theorem local_tests (ht : t ≤ k) : LocalTests k t (width k t) (constant (width k t)) := by
  intro a δ ap al dp dl
  filter_upwards [eventually_ge_atTop (width k t),eventually_gt_atTop 0,
    many_initial (2*t),huge ap dp (width k t)] with n hn np initial large
  intro G cnt A inc
  have setup : Setup G k (width k t) a δ :=
    ⟨ht,by unfold width; omega,by unfold width; omega,hn,np,ap,dl,cnt,initial⟩
  exact ⟨Pick n t,setup.draw,probe k,finish,setup.bounds al dp large inc⟩

/-- The three incidence estimates needed from Appendix G, with constants
chosen independently of the density of the reference family. -/
theorem projection_law (ht : t ≤ k) : Projections k t :=
  projections ht (by unfold width; omega) (constant_pos _) (local_tests ht)

open Trials

/-- The pruning input for the third sample, including the projection law. -/
theorem pruning_law (ht : t ≤ k) (tp : 1 ≤ t) : Pruning k t :=
  Prune.pruning ht tp (projection_law ht)

/-- Only the dense colouring input is used in this implication. -/
theorem prescribing (colouring : ∀ k t, t < k → 2 ≤ t → Colouring k t) : Prescribing :=
  Prune.prescribing (fun _ _ ht _ => projection_law ht.le) colouring

end
end Designs.Testing
