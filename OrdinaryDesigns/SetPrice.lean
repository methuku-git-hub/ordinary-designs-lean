module

public import OrdinaryDesigns.LostSets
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

def boxes (b : ℕ) (H : Site n) :=
  univ.filter fun X : Site n => H ⊆ X ∧ X.card ≤ b

def price (G : Family n t) (a : ℝ) (j : ℕ) (X : Site n) :=
  a^(j.choose t) * n^j * mark G a X / (n:ℝ)^X.card

def cube (b : ℕ) : ℝ := (b+1)*momentBound b

theorem cube_pos (b : ℕ) : 0 < cube b :=
  mul_pos (by positivity) (momentBound_pos b)

theorem price_nn (G : Family n t) (ap : 0 < a) (j : ℕ) (X : Site n) :
    0 ≤ price G a j X := by unfold price mark; positivity

theorem size_sum (ap : 0 < a) (np : 0 < n) (base : tile t H ⊆ G)
    (sub : T ⊆ boxes b H) (cp : 0 < C)
    (bound : ∀ d : ℕ, H.card+d ≤ b → ∀ F ⊆ T, (∀ W ∈ F, W.card = H.card+d) →
      ∑ W ∈ F, weight G a H W ≤ C*n^d) :
    ∑ W ∈ T, price G a H.card W ≤ (b+1)*C := by
  let g := fun W : Site n => W.card-H.card
  have fits (W) (m : W ∈ T) := (mem_filter.mp (sub m)).2
  have s (W) (m : W ∈ T) : g W ∈ range (b+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (fits W m).2))
  have each (d) (_ : d ∈ range (b+1)) :
      ∑ W ∈ T with g W = d, price G a H.card W ≤ C := by
    let F := T.filter fun W => g W = d
    have eq (W) (m : W ∈ F) : W.card = H.card+d := by
      obtain ⟨i,rfl⟩ := mem_filter.mp m
      exact (Nat.add_sub_of_le (card_le_card (fits _ i).1)).symm
    rcases F.eq_empty_or_nonempty with q|⟨Y,l⟩
    · change ∑ W ∈ F, price G a H.card W ≤ C
      rw [q,sum_empty]
      exact cp.le
    have le := (eq Y l).symm.trans_le (fits _ (mem_filter.mp l).1).2
    have rwq (W) (m : W ∈ F) : price G a H.card W = (n:ℝ)⁻¹^d * weight G a H W := by
      rw [price,← mark_eq ap base (fits _ (mem_filter.mp m).1).1,eq W m,pow_add,inv_pow]
      field_simp
    change ∑ W ∈ F, price G a H.card W ≤ C
    rw [sum_congr rfl rwq,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (bound d le F (filter_subset _ _) eq)
      (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹^d)).trans_eq (by rw [inv_pow]; field_simp)
  rw [← sum_fiberwise_of_maps_to (g := g) s]
  apply le_trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

theorem Counts.boxes (cnt : Counts G b a δ) (ap : 0 < a) (dl : δ ≤ 1)
    (np : 0 < n) (hn : b ≤ n) (base : tile t H ⊆ G) :
    ∑ W ∈ Pattern.boxes b H, price G a H.card W ≤ cube b := by
  apply size_sum ap np base (Subset.refl _) (momentBound_pos b)
  intro d le F sub v
  exact cnt.extension_moment ap dl le hn fun W m => ⟨(mem_filter.mp (sub m)).2.1,v W m⟩

end
end Designs.Pattern
