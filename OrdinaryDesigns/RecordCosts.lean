module

public import OrdinaryDesigns.TagWeights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Lopsided

theorem row_record (lp : 0 ≤ l) (a : Light M k tiles l δ) (rp : 0 ≤ r)
    (price : δ + 2*r*delta t K ≤ l) (limit : exp (l*b k t) ≤ 2)
    (A : Family n t) (e : Face n t) :
    ∑ X ∈ records M tiles A K with e ∈ supp (total X.toLeft), bill (2*l) r X ≤ δ := by
  let F := (atoms M k tiles).filter fun f => e ∈ supp f
  calc
    _ ≤ ∑ X ∈ records M tiles A K, ∑ f ∈ F with f ∈ X.toLeft, bill (2*l) r X := by
      rw [sum_filter]
      apply sum_le_sum
      intro X m
      split
      next h =>
        rw [support_total (mem_filter.mp m).2.2.1] at h
        obtain ⟨f,mf,hf⟩ := mem_biUnion.mp h
        have inc : X.toLeft ⊆ atoms M k tiles := (subset_disjSum.mp (record_sub m)).1
        have j : f ∈ F := mem_filter.mpr ⟨inc mf,hf⟩
        exact single_le_sum (fun _ _ => bill_pos _ rp X) (mem_filter.mpr ⟨j,mf⟩)
      exact sum_nonneg fun _ _ => bill_pos _ rp X
    _ ≤ _ := by
      simp_rw [sum_filter (s := F)]
      rw [sum_comm]
      apply le_trans _ (a e)
      apply sum_le_sum
      intro f _
      have h := rooted_record lp a rp price limit A (.inl f)
      rw [sum_filter] at h
      simpa only [mem_toLeft,tagWeight,Sum.elim_inl] using! h

theorem record_costs (lp : 0 ≤ l) (dp : 0 ≤ δ) (a : Light M k tiles l δ) (rp : 0 ≤ r)
    (price : δ + 2*r*delta t K ≤ l) (limit : exp (l*b k t) ≤ 2)
    (A : Family n t) (γ : ℝ) :
    Costs (records M tiles A K) (fails K γ) toRight (tests K)
      (bill (2*l) r) (2*r) (δ*b k t) := by
  refine ⟨fun _ _ => bill_pos _ rp _,fun X _ => fails_poles K γ X,?_,?_⟩
  · intro T
    simpa only [mem_toRight,tagWeight,Sum.elim_inr] using!
      rooted_record lp a rp price limit A (.inr T)
  intro T
  have z := coordinate (records M tiles A K) (fun X => supp (total X.toLeft))
    (covered t {T}) (fun _ _ => bill_pos _ rp _) (row_record lp a rp price limit A)
  apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (single_size t T)) dp))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => bill_pos _ rp _)
  intro X h
  obtain ⟨m,j⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,fun d => (mem_filter.mp j).2 (zero_pair d.symm)⟩

theorem pair_costs (K : Family n k) (t : ℕ) (p : ℝ) :
    Costs (collisions t K) chooseBoth id (fun _ => ∅)
      (fun _ => 4*p^2) (4*p^2*b k t*delta t K) 0 := by
  constructor
  · intro E _
    positivity
  · intro E _
    exact ⟨fun a no D s x m => (mem_insert.mp (s m)).resolve_left (fun e => no (e ▸ m)),
      fun a _ D s => s.trans (subset_insert _ _)⟩
  · intro T
    rw [sum_const,nsmul_eq_mul,mul_comm, mul_assoc (4*p^2)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pair_count K t T) (by positivity)
  intro T
  simp

theorem pair_price {x y : ℝ} (K : Family n k) (t : ℕ) (hp : 0 ≤ p) (small : p ≤ 1/2)
    (yl : exp (2*y) ≤ 2) :
    Affordable K p (collisions t K) chooseBoth id (fun _ => ∅)
      (fun _ => 4*p^2) x y := by
  intro E m
  obtain ⟨sub,c⟩ := mem_powersetCard.mp (mem_filter.mp m).1
  refine ⟨by nlinarith,?_⟩
  unfold chooseBoth
  rw [specified p sub,id_eq,c]
  simp only [card_empty,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ofNat,mul_comm y]
  nlinarith only [mul_le_mul_of_nonneg_left yl (sq_nonneg p)]

end
end Designs.Fourier
