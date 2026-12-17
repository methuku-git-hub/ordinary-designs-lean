module

public import OrdinaryDesigns.MaskPacking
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

variable {H : ι → Family n t} {J : ι → Family n k} {v : ι → Face n k → ℝ} {m : ℕ}

def charge (k t n : ℕ) (p : ℝ) := (k.choose t:ℝ)^2 * ((n:ℝ)^(k-t)*p)^2 * (n:ℝ)^t

def Series (H : ι → Family n t) (J : ι → Family n k) (r m : ℕ) (a p ε : ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (D : Die α) (X : α → Family n k)
    (P : ι → α → Family n k) (V : ι → α → Family n t) (loss : α → ℝ),
    Spread D X (2^r*p) ∧ (∀ i, delta t (X i) ≤ r) ∧
    D.avg loss ≤ r*charge k t n p ∧
    ∀ j, (∀ i, Frame (H j) (J j) (X i) (P j i) (V j i) (loss i)) ∧
      Accurate D (V j) (H j) m (density (k.choose t) a r) ε

theorem start (H : ι → Family n t) (J : ι → Family n k) (m : ℕ) (a : ℝ)
    (hp : 0 < p) (ep : 0 < ε) : Series H J 0 m a p ε := by
  refine ⟨Unit,inferInstance,point,fun _ => ∅,fun _ _ => ∅,fun j _ => H j,fun _ => 0,?_,
    fun _ => delta_empty.le,by rw [point.const,Nat.cast_zero,zero_mul],?_⟩
  · intro U
    rcases eq_empty_or_nonempty U with eq|ne
    · rw [eq,card_empty,pow_zero]
      exact point.upper _
    rw [point.never (fun _ h => ne.ne_empty (subset_empty.mp h))]
    positivity
  intro j
  have emp : covered t (∅ : Family n k) = ∅ := by ext; simp [Thin.cover_mem]
  constructor
  · intro i
    refine ⟨by simp [IsPacking],empty_subset _,empty_subset _,Subset.refl _,?_,?_⟩ <;> simp [emp]
  intro S sub _
  rw [point.sure (fun _ => sub),density,one_pow,sub_self,abs_zero]
  exact ep.le

theorem next_loss [Fintype α] [Fintype β] {D : Die α} {E : Die β}
    {loss : α → ℝ} {R : β → Family n k} (ht : t ≤ k)
    (l : D.avg loss ≤ r*charge k t n p) (h : Spread E R p) :
    (D.prod E).avg (fun i => loss i.1 + (k.choose t:ℝ)*(R i.2 \ alone t (R i.2)).card) ≤
      ((r+1:ℕ):ℝ)*charge k t n p := by
  rw [Die.add,D.left E loss,D.right E
    (fun i => (k.choose t:ℝ)*(R i \ alone t (R i)).card),E.mul,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  apply add_le_add l
  exact (mul_le_mul_of_nonneg_left (h.collisions ht) (Nat.cast_nonneg (k.choose t))).trans_eq
    (by unfold charge; ring)

theorem Series.step [Fintype ι] (ht : t ≤ k) (weights : ∀ j, Weights (H j) F (J j) (v j) C)
    (ap : 0 ≤ a) (al : a ≤ 1) (hp : 0 < p) (hl : p ≤ 1)
    (cap : ∀ j B, a*v j B ≤ p) (pairs : ∀ j, PairBound t (J j) (v j) δ)
    (dp : 0 < δ) (ep : 0 < ε) (tiny : ((k.choose t:ℝ)+4)*δ ≤ ε^2)
    (old : Series H J r (m+2*k.choose t) a p δ) :
    Series H J (r+1) m a p ((m:ℝ)^2*δ + m*ε + δ) := by
  obtain ⟨α,inst,D,X,P,V,loss,h,b,z,g⟩ := old
  obtain ⟨β,inst',E,R,Y,q,u⟩ := common_round v hp hl
    (fun j B => mul_nonneg ap ((weights j).pos B)) cap
  refine ⟨α × β,inferInstance,D.prod E,fun i => X i.1 ∪ alone t (R i.2),
    fun j i => addBlocks (J j) (P j i.1) (V j i.1) (R i.2) (Y j i.2),
    fun j i => nextRows (J j) (V j i.1) (Y j i.2),
    fun i => loss i.1 + (k.choose t:ℝ)*(R i.2 \ alone t (R i.2)).card,
    ?_,fun i => (delta_union _ _ _).trans (Nat.add_le_add (b _) (alone_packs _ _)),
    next_loss ht z q,?_⟩
  · rw [show (2:ℝ)^(r+1)*p = 2*(2^r*p) by rw [pow_succ',mul_assoc]]
    have sub : Spread E (fun i => alone t (R i)) p :=
      q.sub (W := fun i => alone t (R i)) (fun i => filter_subset _ _)
    have le : p ≤ 2^r*p := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
    have bound := h.combine sub hp.le le
    exact bound
  intro j
  obtain ⟨sp,sl⟩ := density_bounds ap (k.choose t) r
  exact ⟨fun i => ((g j).1 i.1).step ((u j).1 i.2),
    advance (h := m) ht (weights j) (pairs j) ap al sp sl (g j).2 (u j).2 ep dp tiny⟩

end
end Designs.Masks
