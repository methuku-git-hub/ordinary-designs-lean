module

public import OrdinaryDesigns.EmptyRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {n k t d l : ℕ}

def rate (n k t : ℕ) := (b k t : ℝ) / N n t

def sharedRate (n k t : ℕ) := rate n k t * (Designs.d k t / ((n-t : ℕ) : ℝ))

def emptyCost (n k t l : ℕ) :=
  ((N n t : ℝ)*(1-rate n k t)^l)⁻¹ + (exp (l*(4*sharedRate n k t)) - 1)

theorem rate_nonneg (n k t : ℕ) : 0 ≤ rate n k t := by unfold rate; positivity
theorem shared_nonneg (n k t : ℕ) : 0 ≤ sharedRate n k t := by unfold sharedRate rate; positivity

theorem miss_both (hk : t < k) (hn : k ≤ n) (ld : l ≤ d)
    (small : rate n k t ≤ 1/2) {e f : Face n t} (ne : e ≠ f) :
    chance (fun x : Word n k t d => missed (hits t e) l x ∧ missed (hits t f) l x) ≤
      (1 + (exp (l*(4*sharedRate n k t)) - 1)) * ((1-rate n k t)^l)^2 := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  let A := hits (k := k) t e
  let B := hits (k := k) t f
  have eq : (fun x : Word n k t d => missed A l x ∧ missed B l x) =
      missed (d := d) (fun u => A u ∨ B u) l := by
    ext x
    simp [missed,forall_and]
  rw [eq,chance_miss _ ld,add_sub_cancel,Real.exp_nat_mul,pow_right_comm,← mul_pow]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (chance_le _))
  rw [chance_or,show chance A = rate n k t from hit_mass hk.le hn e,
    show chance B = rate n k t from hit_mass hk.le hn f]
  have joint : chance (fun u => A u ∧ B u) ≤ sharedRate n k t := together_mass hk hn ne
  have cap := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*sharedRate n k t))
    (sq_nonneg (1-rate n k t))
  have base : 1 ≤ 4*(1-rate n k t)^2 := by nlinarith
  linarith only [sq_nonneg (rate n k t),joint,cap,
    mul_le_mul_of_nonneg_left base (shared_nonneg n k t)]

theorem vacant (hk : t < k) (hn : k ≤ n) (ld : l ≤ d) (small : rate n k t ≤ 1/2) :
    chance (fun x : Word n k t d => ¬ ∃ e : Face n t, missed (hits t e) l x) ≤
      emptyCost n k t l := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  let P := fun (e : Face n t) (x : Word n k t d) => missed (hits t e) l x
  have eq (e) : chance (P e) = (1-rate n k t)^l := by
    rw [show P e = missed (d := d) (hits (k := k) t e) l from rfl,chance_miss _ ld,
      hit_mass hk.le hn,rate]
  have pos : 0 < (Fintype.card (Face n t) : ℝ) * (1-rate n k t)^l := by
    rw [face_count]
    exact mul_pos (Nat.cast_pos.mpr (row_pos hk.le hn)) (pow_pos (by linarith) _)
  have h := none_bound P eq (fun _ _ ne => miss_both hk hn ld small ne)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (shared_nonneg _ _ _))))) pos
  rw [face_count] at h
  exact h

theorem vacant_left {x : Word n k t d} {e : Face n t} (miss : missed (hits t e) l x)
    (F : Family n k) (h m C : ℕ) (pos : 0 < quota h m C) :
    e ∈ exceptional l h m C x ∧ degree (trace (exceptional l h m C x) F (history x) l) e.val = 0 := by
  have empty : marks l x e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨jl,mark⟩ := (mem_filter.mp hj).2
    exact miss j jl (mark ▸ flag_inc (x j))
  have he : e ∈ exceptional l h m C x :=
    mem_filter.mpr ⟨mem_univ _,by rw [empty,card_empty]; exact pos⟩
  refine ⟨he,?_⟩
  rw [trace_degree he,degree,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨mem,et⟩ := mem_filter.mp ht
  obtain ⟨j,hj,rfl⟩ := mem_history.mp (mem_sdiff.mp mem).1
  exact miss j hj et

end
end Designs.Draw
