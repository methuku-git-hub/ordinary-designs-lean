module

public import OrdinaryDesigns.Partitions
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}

variable {Y D J : ℕ} {F : Family n (d+1)}


def density (d Y : ℕ) := 4*(d+1)*(4*Y*(d+1))^d
def factor (d : ℕ) := 2*16^d*(4*(d+1))^d

theorem divisible_size (div : Divisible (d+1) (Residual.loadOf W)) : d+1 ∣ W.card := by
  have a := div 0 (by decide) ⟨∅,rfl⟩
  simp only [L,Nat.sub_zero,Nat.choose_one_right,empty_subset,filter_true,
    Residual.loadOf] at a
  simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] using a

theorem matching_supply (pn : 0 < n) (div : Divisible (d+1) (Residual.loadOf W))
    (many : n ≤ 4*Y*W.card) (ban : density d Y * delta 1 F ≤ B n (d+1) 1) :
    ∃ S : Finset (Family n (d+1)), S.Nonempty ∧ (∀ Q ∈ S, Perfect W F Q) ∧
      ∀ T : Family n (d+1), (n^d)^T.card * (S.filter fun Q => T ⊆ Q).card ≤
        (factor d*Y^d)^T.card * S.card := by
  obtain ⟨r,size⟩ := divisible_size div
  have big : n ≤ 4*Y*(d+1)*r := by rwa [Nat.mul_assoc _ (d+1),← size]
  have rp : 0 < r := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at big; omega
  have ap : 0 < 4*Y*(d+1) :=
    Nat.pos_of_ne_zero fun z => by rw [z,zero_mul] at big; omega
  have up : n^d ≤ (4*Y*(d+1))^d*r^d := by rw [← mul_pow]; exact Nat.pow_le_pow_left big _
  have small : 4*((d+1)*delta 1 F) ≤ r^d := by
    have full : B n (d+1) 1 ≤ n^d := by
      rw [B,Designs.d,Nat.add_sub_cancel]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d) ap)
    apply le_trans _ (ban.trans (full.trans up))
    unfold density
    exact le_of_eq (by ring)
  obtain ⟨S,ne,ok,spread⟩ := uniform_partitions F size rp small
  refine ⟨S,ne,ok,?_⟩
  intro T
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left up _)).trans
  rw [mul_pow ((4*Y*(d+1))^d),Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ (spread T)).trans_eq
  rw [← Nat.mul_assoc,← mul_pow,show (4*Y*(d+1))^d * (2 * 16^d) = factor d*Y^d by
    rw [show 4*Y*(d+1) = (4*(d+1))*Y by ring,mul_pow]
    unfold factor; ring]

theorem card_covered {k : ℕ} {T : Family n k} (pack : IsPacking 1 T) :
    (covered 1 T).card = k*T.card := by
  have eq := flag_count (t := 1) T (⟨∅,rfl⟩ : Face n 0) (by decide)
  have one (e : Face n 1) :
      degree T e.val = if 0 < degree T e.val then 1 else 0 := by
    have b := (degree_le_delta T e).trans pack
    split <;> omega
  simp only [L,Nat.sub_zero,Nat.choose_one_right,empty_subset,filter_true] at eq
  have a : (covered 1 T).card = ∑ e : Face n 1, degree T e.val := by
    rw [covered,card_filter]
    exact sum_congr rfl fun e _ => (one e).symm
  rw [a,eq,Nat.mul_comm]
  simp [degree]

theorem test_covered {k : ℕ} {F Q T : Family n k} (ok : Perfect W F Q) (sub : T ⊆ Q) :
    covered 1 T ⊆ W ∧ (covered 1 T).card = k*T.card := by
  refine ⟨?_,card_covered ?_⟩
  · intro e he
    have a := (mem_filter.mp he).2.trans_le (degree_mono sub e.val)
    rw [ok.2.2,Residual.loadOf] at a
    split at a; assumption; omega
  apply Finset.sup_le
  exact fun e _ => (degree_mono sub e.val).trans ((degree_le_delta Q e).trans ok.2.1)

end
end Designs.Transversal
