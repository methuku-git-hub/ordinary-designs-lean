module

public import OrdinaryDesigns.MaskVariance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Masks
open Finset Real Filter Topology
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι γ : Type} {n k t r b d q j : ℕ} {a p c s δ ε C : ℝ}
  {G A L S : Family n t} {F X K : Family n k} {e u : Face n t} {B T : Face n k}

open Signed Balance
variable {U Y : Family n k} {w : Face n k → ℝ}

def active (K : Family n k) (L : Family n t) (Y : Family n k) :=
  Y.filter fun T => T ∈ K ∧ trace t T ⊆ L

def nextRows (K : Family n k) (L : Family n t) (Y : Family n k) :=
  L \ covered t (active K L Y)

def danger (K : Family n k) (S L : Family n t) :=
  (hit K S).filter fun T => trace t T ⊆ L

theorem danger_sum (K : Family n k) (S L : Family n t) (w : Face n k → ℝ) :
    ∑ T ∈ danger K S L, w T = rate K w S L := by
  simp only [danger,rate,liveWeight,Draw.bit,mul_ite,mul_one,mul_zero,sum_filter]

theorem survive_iff :
    S ⊆ nextRows K L Y ↔ S ⊆ L ∧ Disjoint (danger K S L) Y := by
  constructor
  · intro m
    refine ⟨m.trans sdiff_subset,disjoint_left.mpr ?_⟩
    intro T q y
    obtain ⟨h,l⟩ := mem_filter.mp q
    obtain ⟨k,d⟩ := mem_filter.mp h
    obtain ⟨e,es,et⟩ := not_disjoint_iff.mp d
    exact (mem_sdiff.mp (m es)).2
      (Thin.cover_mem.mpr ⟨T,mem_filter.mpr ⟨y,k,l⟩,in_trace.mp et⟩)
  rintro ⟨m,d⟩ e es
  refine mem_sdiff.mpr ⟨m es,?_⟩
  intro c
  obtain ⟨T,h,l⟩ := Thin.cover_mem.mp c
  obtain ⟨y,k,s⟩ := mem_filter.mp h
  exact disjoint_left.mp d (mem_filter.mpr ⟨mem_filter.mpr ⟨k,
    not_disjoint_iff.mpr ⟨e,es,in_trace.mpr l⟩⟩,s⟩) y

variable [Fintype α] [Fintype β] {E : Die β} {Z : β → Family n k}

theorem Avoids.step (av : Avoids E Z w a) (K : Family n k) (S L : Family n t) :
    E.prob (fun i => S ⊆ nextRows K L (Z i)) =
      bit (S ⊆ L)*exp (-(a*rate K w S L)) := by
  rw [E.same (fun i => survive_iff (S := S) (K := K) (L := L) (Y := Z i)),
    E.constant_and (fun i => Disjoint (danger K S L) (Z i)) (S ⊆ L),av _,danger_sum]

theorem Avoids.survival (av : Avoids E Z w a) (D : Die α) (V : α → Family n t)
    (K : Family n k) (S : Family n t) :
    (D.prod E).prob (fun i => S ⊆ nextRows K (V i.1) (Z i.2)) =
      D.avg (fun i => bit (S ⊆ V i)*exp (-(a*rate K w S (V i)))) := by
  rw [Die.prob,D.fubini]
  exact D.congr fun i => av.step K S (V i)

theorem decay_diff {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) :
    |exp (-x)-exp (-y)| ≤ |x-y| := by
  have half (u v : ℝ) (up : 0 ≤ u) : exp (-u) - exp (-v) ≤ |v-u| := by
    have q := mul_le_mul_of_nonneg_left (add_one_le_exp (u-v)) (exp_pos (-u)).le
    rw [← exp_add,show -u+(u-v) = -v by ring] at q
    have h := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (show -u ≤ 0 from
      neg_nonpos.mpr up)) (abs_nonneg (v-u))
    have l := mul_le_mul_of_nonneg_left (le_abs_self (v-u)) (exp_pos (-u)).le
    linarith only [q,h,l]
  exact abs_sub_le_iff.mpr ⟨by rw [abs_sub_comm]; exact half x y xp,half y x yp⟩

end
end Designs.Masks
