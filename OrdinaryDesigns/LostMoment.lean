module

public import OrdinaryDesigns.LostPattern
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

variable [Fintype ι]

theorem Counts.spoiled_moment (cnt : Counts G b a δ) (ap : 0 < a) (dp : 0 < δ)
    (inc : A ⊆ G) (good : Supply A b a δ e) (m : e ∈ A)
    (sub : U ⊆ V) (bv : V.card ≤ b) (hz : Set.InjOn z ↑U) (i : U.image z = e.val) :
    (∑ f ∈ placements G ∅ V U z with spoiled G A (V.image f),
      weight G a e.val (V.image f)) ≤ momentBound b*δ*n^(V.card-U.card) := by
  let F := (placements G ∅ V U z).filter fun f => spoiled G A (V.image f)
  let T := req (V.powersetCard t) V U
  let g := fulfilled G V U
  have s (f : ι → Fin n) (_ : f ∈ F) : g f ∈ T.powerset :=
    mem_powerset.mpr (filter_subset _ _)
  have cost (R) (l : R ∈ T.powerset) :
      ∑ f ∈ F with g f = R, weight G a e.val (V.image f) ≤
        2*δ*(n:ℝ)^(V.card-U.card) := by
    have q := mem_powerset.mp l
    have sz (E) (h : E ∈ R) := (mem_powersetCard.mp (mem_filter.mp (q h)).1).2
    have up := cnt.lost inc good sz sub hz i bv
    rw [expected,req_self q] at up
    have inR : F.filter (fun f => g f = R) ⊆ placements G R V U z \ placements A R V U z := by
      intro f k
      obtain ⟨j,rfl⟩ := mem_filter.mp k
      obtain ⟨p,h⟩ := mem_filter.mp j
      exact mem_sdiff.mpr ⟨fulfilled_placement p,missing_pattern (mem_placements.mp p) i m h⟩
    calc
      _ = ∑ _f ∈ F with g _f = R, (a⁻¹)^R.card := by
        apply sum_congr rfl
        intro f h
        obtain ⟨j,rfl⟩ := mem_filter.mp h
        obtain ⟨inj,fixed,_⟩ := mem_placements.mp (mem_filter.mp j).1
        have r : U.image f = e.val := (image_congr
          (show ∀ j ∈ U, f j = z j from fun j h => fixed j (Or.inl h))).trans i
        rw [weight,← r,← fulfilled_size sub inj]
      _ ≤ (2*δ*(a^R.card*n^(V.card-U.card)))*(a⁻¹)^R.card := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inR)).trans up)
          (by positivity)
      _ = 2*δ*n^(V.card-U.card) := by rw [inv_pow]; field_simp
  rw [← sum_fiberwise_of_maps_to (g := g) s]
  apply le_trans (sum_le_sum cost)
  have j : T.card ≤ 2^b := (card_le_card
    (show T ⊆ V.powerset from fun _ m => mem_powerset.mpr (mem_filter.mp m).2.1)).trans
      (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) bv)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,momentBound,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j) zero_le_two)
        dp.le) (by positivity)

end
end Designs.Pattern
