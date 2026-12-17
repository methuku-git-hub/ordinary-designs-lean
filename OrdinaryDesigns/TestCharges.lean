module

public import OrdinaryDesigns.TestExpense
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

variable {P : α → Probe n k t} {box : Site n → α → Site n}

theorem Bounds.failed (h : Bounds μ P box G A b a δ M) (cnt : Counts G b a δ)
    (ap : 0 < a) (dp : 0 < δ) (dl : δ ≤ 1) (mp : 0 < M) (np : 0 < n) (hn : b ≤ n)
    (inc : A ⊆ G) (m : u ∈ A) (good : Supply A b a δ u) :
    ∑ i ∈ μ.support, μ.p i * ((P i).failures A u).card ≤ 2*major b M*δ := by
  let Q (e : Face n t) (i : α) := ¬(P i).Prepared A e ∧ (P i).Reaches e.val u
  let F := fun X => M * (price G a t X * risk G A δ X)
  have eq (i : α) : (((P i).failures A u).card:ℝ) =
      ∑ e ∈ A, (1:ℝ) * bit (Q e i) := by
    exact (one_mul _).symm.trans (filter_cost (T := A) (fun e => Q e i) 1)
  have per (e) (j : e ∈ A) (X) (x : X ∈ boxes b u.val) :
      1*μ.prob (fun i => box e.val i = X ∧ Q e i) ≤ F X := by
    rw [one_mul]
    exact le_trans (Law.mono (fun _ _ y => ⟨y.1,y.2.1⟩)) (h.failure e j X (mem_filter.mp x).2.2)
  have lim := cnt.risk ap dp dl np hn inc good m
  simp_rw [eq]
  apply (Law.by_box (T := A) (cost := fun _ => 1) (F := F) (H := u.val) (b := b)
    (μ := μ) (box := fun e i => box e.val i) (Q := Q) Subtype.val_injective
    (fun _ _ => zero_le_one) (fun _ => mul_nonneg mp.le
      (mul_nonneg (price_nn _ ap _ _) (risk_nn _ _ dp _)))
    (fun e _ => h.size _ e.property.le)
    (fun e _ i l q => h.reaches e.val e.property.le i l u q.2) per).trans
  unfold F
  rw [← mul_sum,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ 2^b*M)).trans_eq
    (by unfold major; ring)

theorem Bounds.search_cost (h : Bounds μ P box G A b a δ M) (cnt : Counts G b a δ)
    (ap : 0 < a) (dl : δ ≤ 1) (mp : 0 < M) (np : 0 < n) (hn : b ≤ n)
    (ht : t ≤ k) (inc : A ⊆ G) (m : B ∈ Balance.legal A (∅ : Family n k)) :
    scale n k t t a * (∑ i ∈ μ.support, μ.p i * ((P i).search A B).card) ≤ major b M := by
  let Q (e : Face n t) (i : α) := (P i).Prepared A e ∧ B.val ⊆ (P i).X e
  let z := scale n k t t a
  have zp := scale_pos ap np k t t
  have eq (i : α) : z * (μ.p i * ((P i).search A B).card) =
      μ.p i * ∑ e ∈ A, z * bit (Q e i) := by
    rw [mul_left_comm]
    exact congrArg _ (filter_cost (T := A) (fun e => Q e i) z)
  have per (e) (j : e ∈ A) (X) (x : X ∈ boxes b B.val) :
      z*μ.prob (fun i => box e.val i = X ∧ Q e i) ≤ M*price G a k X := by
    have q := (Law.mono (Q := fun i => box e.val i = X ∧ Q e i) (fun _ _ y => y.1)).trans
      (h.row e j X (mem_filter.mp x).2.2)
    apply (mul_le_mul_of_nonneg_left q zp.le).trans_eq
    rw [mul_left_comm,search_scale ht]
  have g : tile t B.val ⊆ G := fun e j => inc ((mem_filter.mp m).2.2 e (mem_filter.mp j).2)
  have lim := cnt.boxes ap dl np hn g
  rw [B.property] at lim
  change z * _ ≤ _
  rw [mul_sum]
  simp_rw [eq]
  apply (Law.by_box (T := A) (cost := fun _ => z) (F := fun X => M*price G a k X)
    (H := B.val) (b := b) (μ := μ) (box := fun e i => box e.val i) (Q := Q)
    Subtype.val_injective (fun _ _ => zp.le) (fun _ => mul_nonneg mp.le (price_nn _ ap _ _))
    (fun e _ => h.size _ e.property.le)
    (fun e _ i l q => (h.search e i l) ▸ q.2) per).trans
  rw [← mul_sum,major,← mul_assoc]
  exact mul_le_mul_of_nonneg_left lim (by positivity)

end
end Designs.Testing
