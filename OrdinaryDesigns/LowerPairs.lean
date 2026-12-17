module

public import OrdinaryDesigns.PairScales
public import OrdinaryDesigns.TilePartition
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

open Poisson Signed

theorem sample_degree (t : ℕ) (W : Finset (Fin w)) (X : Finset (Fin w ↪ Fin n))
    (Y : Site n) :
    (degree (sample t (points W) X) Y:ℝ) ≤ ∑ i ∈ X, rowsAt t W i Y := by
  have s : (sample t (points W) X).filter (fun e => Y ⊆ e.val) ⊆
      X.biUnion fun f => (tile t (points W f)).filter fun e => Y ⊆ e.val := by
    intro e m
    obtain ⟨m,v⟩ := mem_filter.mp m
    obtain ⟨a,f,b,u⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨f,b,mem_filter.mpr ⟨mem_filter.mpr ⟨a,u⟩,v⟩⟩
  unfold rowsAt degree
  exact_mod_cast (card_le_card s).trans card_biUnion_le

def LowerPairs (t : ℕ) (W : Finset (Fin w)) (a ξ : ℝ) (X : Finset (Fin w ↪ Fin n)) :=
  Mixing t a (4*gain w t) ξ (fun Y => ∑ f ∈ X, tilesAt W f Y) ∧
  Mixing t a 4 ξ (fun Y => degree (sample t (points W) X) Y)

/-- Lower-face pair estimates. The two families may be chosen after
seeing the whole sample, and may each contain faces of different sizes. -/
theorem lower_pairs (tw : t ≤ W.card) (sp : 0 < s) (ss : s ≤ 1)
    (xp : 0 < ξ) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, pr (univ : Finset (Fin w ↪ Fin n)) (rate n t W s)
      (fun X => ¬LowerPairs t W (tick s) ξ X) ≤ ε := by
  have ap := (half_pos sp).trans_le (tick_large sp.le ss)
  filter_upwards [simultaneous t ap (by positivity : (0:ℝ) < (2^w:ℝ)^3) xp (half_pos ep),
    eventually_ge_atTop w,eventually_gt_atTop 0,eventually_ge_atTop (4*t)] with n ok hn np large
  have rp := rate_nonneg n t W sp.le
  have rs := rate_le n t W s
  have a := ok (cuts (tilesAt W)) univ _ rp rs
    (fun I _ B _ D _ f _ => bounded_tiles W I B D f)
  have b := ok (cuts (rowsAt t W)) univ _ rp rs
    (fun I _ B _ D _ f _ => bounded_rows t W I B D f)
  rw [pr_split _ _ _ (Excess (cuts (tilesAt W)) univ t (rate n t W s) (tick s) ξ)]
  apply le_trans _ (le_of_eq (add_halves ε))
  refine add_le_add (le_trans (pr_mono rp rs ?_) a) (le_trans (pr_mono rp rs ?_) b)
  · exact fun _ _ h => h.2
  intro X _ h
  by_contra no
  apply h.1
  have gp := zero_le_one.trans (gain_one w t)
  have tile := mixing ap (mul_nonneg zero_le_two gp) xp.le
    (tiles_pairs hn np large tw sp ss) h.2
  have row := mixing ap zero_le_two xp.le (rows_pairs hn np tw sp ss) no
  rw [show (2:ℝ)*(2*gain w t) = 4*gain w t by ring] at tile
  rw [show (2:ℝ)*2 = 4 by norm_num] at row
  exact ⟨tile,row.mono (sample_degree t W X)⟩

end
end Designs.Cut
