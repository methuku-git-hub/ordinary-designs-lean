module

public import OrdinaryDesigns.SetPrice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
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

open Fourier Draw Cut
variable {A : Family n t} {e e' u : Face n t} {H I Y W : Site n}
  {R : Finset (Finset ι)} {ξ : ℝ}

open Signed
variable {T : Finset (Site n)} {d : ℕ}

variable {C : ℝ} {j : ℕ}

def risk (G A : Family n t) (δ : ℝ) (W : Site n) := δ + bit (spoiled G A W)

theorem risk_nn (G A : Family n t) (dp : 0 < δ) (W : Site n) : 0 ≤ risk G A δ W :=
  add_nonneg dp.le (bit_pos _)

theorem tile_single (m : e ∈ G) : tile t e.val ⊆ G := by
  intro u l
  have eq := eq_of_subset_of_card_le (mem_filter.mp l).2 (by rw [e.property,u.property])
  exact (show u = e from Subtype.ext eq).symm ▸ m

theorem Counts.spoiled_price (cnt : Counts G b a δ) (ap : 0 < a) (dp : 0 < δ)
    (np : 0 < n) (hn : b ≤ n) (inc : A ⊆ G) (good : Supply A b a δ e) (m : e ∈ A) :
    ∑ W ∈ Pattern.boxes b e.val with spoiled G A W, price G a t W ≤ cube b*δ := by
  rw [cube,mul_assoc]
  have q : (fun W => price G a t W) = (fun W => price G a e.val.card W) := by rw [e.property]
  rw [q]
  apply size_sum ap np (tile_single (inc m)) (filter_subset _ _)
    (mul_pos (momentBound_pos b) dp)
  intro d le F s eq
  rw [e.property] at le eq
  apply cnt.spoiled_sets ap dp inc good m le hn
  intro W l
  obtain ⟨q,v⟩ := mem_filter.mp (s l)
  exact ⟨(mem_filter.mp q).2.1,eq W l,v⟩

theorem Counts.risk (cnt : Counts G b a δ) (ap : 0 < a) (dp : 0 < δ) (dl : δ ≤ 1)
    (np : 0 < n) (hn : b ≤ n) (inc : A ⊆ G) (good : Supply A b a δ e) (m : e ∈ A) :
    ∑ W ∈ Pattern.boxes b e.val, price G a t W * Pattern.risk G A δ W ≤ 2*cube b*δ := by
  have all := cnt.boxes ap dl np hn (tile_single (inc m))
  rw [e.property] at all
  have h (W : Site n) : price G a t W * bit (spoiled G A W) =
      if spoiled G A W then price G a t W else 0 := by
    by_cases i : spoiled G A W <;> simp [i]
  simp only [Pattern.risk,mul_add,h,sum_add_distrib,← sum_filter,← sum_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right all dp.le)
    (cnt.spoiled_price ap dp np hn inc good m)).trans_eq (by ring)

end
end Designs.Pattern
