module

public import OrdinaryDesigns.LocalRecord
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

open Signed
variable {m h : ℕ} {H Y : Finset (Fin n)} {T : Family n t}

def record (Y : Finset (Fin n)) (f : Word n t M) :=
  (meet Y f).image fun e => (e,f e)

omit [NeZero M] in
theorem record_size (Y : Finset (Fin n)) (f : Word n t M) :
    (record Y f).card = (meet Y f).card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

omit [NeZero M] in
theorem record_read (eq : record Y f = record Y g)
    (e : Face n t) (h : ¬ Disjoint e.val Y) (p : f e ≠ 0) : f e = g e := by
  have a : (e,f e) ∈ record Y f :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_supp.mpr p,h⟩)
  rw [eq] at a
  obtain ⟨u,_,r⟩ := mem_image.mp a
  obtain rfl : u = e := congrArg Prod.fst r
  exact (congrArg Prod.snd r).symm

omit [NeZero M] in
theorem record_inj (ht : t ≤ k) (ys : Y ⊆ H) (yc : Y.card = k-t)
    (val : Valid k {tile t H} (tile t H) f) (good : Valid k {tile t H} (tile t H) g)
    (eq : record Y f = record Y g) : f = g := by
  apply determined ht ys yc val good
  intro e h
  by_cases a : f e = 0
  · by_cases b : g e = 0
    · exact a.trans b.symm
    exact (record_read eq.symm e h b).symm
  exact record_read eq e h a

theorem record_mem (ht : t ≤ k) (ys : Y ⊆ H) (yc : Y.card = k-t)
    (a : f ∈ localWords M k (tile t H)) :
    record Y f ∈ ((tile t H ×ˢ (univ : Finset (ZMod M))).powerset.filter
      fun V => V.Nonempty) := by
  obtain ⟨m,ne⟩ := mem_filter.mp a
  have good := mem_code.mp m
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,nonempty_iff_ne_empty.mpr ?_⟩
  · intro x hx
    obtain ⟨e,h,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨by_contra (fun out => mem_supp.mp (mem_filter.mp h).1
      (good.1 _ out)),mem_univ _⟩
  intro empty
  apply ne
  apply record_inj ht ys yc good valid_zero
  rw [empty]
  simp [record,meet,supp]

theorem subset_exp {α : Type} (S : Finset α) (x : ℝ) :
    ∑ V ∈ S.powerset with V.Nonempty, exp (-x * V.card) ≤
      exp (S.card * exp (-x)) - 1 := by
  have h := all_subsets S (fun _ => exp (-x)) (fun _ => (exp_pos _).le)
  have eq : (S.powerset.filter fun V => V.Nonempty) = S.powerset.erase ∅ := by
    ext U
    simp [nonempty_iff_ne_empty,and_comm]
  rw [eq]
  simp only [prod_const,← exp_nat_mul,sum_const,nsmul_eq_mul] at h
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),card_empty,Nat.cast_zero,
    zero_mul,exp_zero] at h
  rw [le_sub_iff_add_le,add_comm]
  simpa only [mul_comm (-x)] using h

end
end Designs.Fourier
