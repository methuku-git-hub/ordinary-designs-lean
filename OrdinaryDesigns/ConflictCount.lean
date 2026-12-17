module

public import OrdinaryDesigns.MissingFaces
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

def copies (t : ℕ) (f : Fin w ↪ Fin n) := tile t (points univ f)

theorem copies_eq (t : ℕ) (f : Fin w ↪ Fin n) :
    copies t f = (univ : Family w t).map (place f t) := by
  rw [copies,points,place_tile,show tile t (univ : Finset (Fin w)) = univ by
    ext; simp [tile]]

def throughSome (w : ℕ) (G : Family n t) :=
  G.biUnion fun e => containing (univ : Finset (Fin w)) e.val

theorem through_iff {f : Fin w ↪ Fin n} :
    f ∈ throughSome w G ↔ ∃ e ∈ G, e ∈ copies t f := by
  simp [throughSome,containing,sites,copies,tile]

theorem through_count (w : ℕ) (G : Family n t) :
    (throughSome w G).card ≤ G.card*multiplicity n t (univ : Finset (Fin w)) := by
  apply card_biUnion_le.trans
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (multiplicity_eq _ i.property).ge

def widthCost (w : ℕ) := 2^w * w.factorial * 2^w

theorem multiplicity_upper (hn : 2*w ≤ n) (le : t ≤ w) :
    n^t * multiplicity n t (univ : Finset (Fin w)) ≤ widthCost w * n.descFactorial w := by
  have a : n^t ≤ 2^w * w.factorial * n.choose t := by
    have z := Nat.pow_sub_le_descFactorial n t
    apply le_trans (b := 2^t * n.descFactorial t)
    · refine le_trans ?_ (Nat.mul_le_mul_left _ z)
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
      (Nat.factorial_le le))
  apply (Nat.mul_le_mul_right _ a).trans
  rw [mul_assoc,multiplicity_count (by omega),card_univ,Fintype.card_fin]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))).trans_eq
  unfold widthCost
  ring

theorem through_small (hn : 2*w ≤ n) (le : t ≤ w) (m : E*G.card ≤ b*n^t) :
    E*(throughSome w G).card ≤ b*widthCost w * Fintype.card (Fin w ↪ Fin n) := by
  apply (Nat.mul_le_mul_left E (through_count w G)).trans
  rw [← mul_assoc,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ m).trans
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (multiplicity_upper hn le)

def unfit (w : ℕ) (G : Family n t) (F : Family n k) :=
  throughSome w (univ \ G) ∪ throughSome w F

theorem unfit_bound (ht : t ≤ k) (sz : k ≤ w) (hn : 2*w ≤ n)
    (host : Dense E G) (few : E*delta t F ≤ B n k t) :
    E*(unfit w G F).card ≤ (t+1)*widthCost w*Fintype.card (Fin w ↪ Fin n) := by
  have a := through_small hn (ht.trans sz) (outside_count host)
  have b := through_small hn sz (b := 1) (by simpa using forbidden_count ht few)
  apply (Nat.mul_le_mul_left E (card_union_le _ _)).trans
  rw [mul_add,add_mul,add_mul]
  exact Nat.add_le_add a b

end
end Designs.Trials
