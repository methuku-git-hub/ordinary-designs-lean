module

public import OrdinaryDesigns.MeanCharge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Cut
open Finset Real Draw Filter Topology Fourier Pattern
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A X : Finset α} {J U V : Finset ι} {f : α → ℝ}
  {p a s δ C u ε ξ : ℝ} {n t : ℕ}

variable {I H Y Z : Site n} {B D : Finset (Site n)}
  {R : α → Site n → ℝ} {w : ℕ} {W : Finset (Fin w)}

open Poisson

theorem pair_scale (hn : 0 < n) (ap : 0 < a) (y : Y.card < t) (z : Z.card < t)
    (C : ℝ) :
    C/reference t a (Y ∩ Z) * reference t a Y * reference t a Z * n^(Y ∪ Z).card =
      C*a*n^t := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have eq := card_union_add_card_inter Y Z
  have le := (card_le_card (inter_subset_left : Y ∩ Z ⊆ Y)).trans y.le
  have pe : (n:ℝ)^(t-Y.card) * n^(t-Z.card) * n^(Y ∪ Z).card =
      n^t * (n:ℝ)^(t-(Y ∩ Z).card) := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  unfold reference
  field_simp
  linarith only [congrArg (fun x : ℝ => C*x) pe]

theorem to_mean (hn : 0 < n) (ap : 0 < a)
    (h : ∀ Y : Site n, Y.card ≤ 2*t → p * (∑ i ∈ A, R i Y) * n^Y.card ≤ C*a*n^t) :
    PairMean A R t a C p := by
  intro Y l Z r
  have y := (mem_filter.mp l).2
  have z := (mem_filter.mp r).2
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^(Y ∪ Z).card)).mp
  rw [pair_scale hn ap y z]
  exact h _ ((card_union_le Y Z).trans (by omega))

theorem rows_pairs (hn : w ≤ n) (np : 0 < n) (tw : t ≤ W.card)
    (sp : 0 < s) (ss : s ≤ 1) :
    PairMean (univ : Finset (Fin w ↪ Fin n)) (rowsAt t W) t (tick s) 2 (rate n t W s) :=
  to_mean np ((half_pos sp).trans_le (tick_large sp.le ss))
    (fun Y _ => rows_mean hn tw sp.le ss Y)

theorem tiles_pairs (hn : w ≤ n) (np : 0 < n) (large : 4*t ≤ n) (tw : t ≤ W.card)
    (sp : 0 < s) (ss : s ≤ 1) :
    PairMean (univ : Finset (Fin w ↪ Fin n)) (tilesAt W) t (tick s)
      (2*gain w t) (rate n t W s) :=
  to_mean np ((half_pos sp).trans_le (tick_large sp.le ss))
    (fun _ m => tiles_mean hn large tw sp.le ss m)

end
end Designs.Cut
