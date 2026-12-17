module

public import OrdinaryDesigns.MaskDuration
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

theorem Die.tail [Fintype α] (D : Die α) (f : α → ℝ)
    (pos : ∀ i, 0 ≤ f i) (cp : 0 < c) (le : D.avg f ≤ c/4) :
    D.prob (fun i => c < f i) ≤ 1/4 := by
  have q : ∀ i, c * bit (c < f i) ≤ f i := by
    intro i
    by_cases h : c < f i
    · rw [bit_yes h,mul_one]
      exact h.le
    rw [bit_no h,mul_zero]
    exact pos i
  apply le_of_mul_le_mul_left _ cp
  rw [Die.prob,← D.mul]
  exact (D.mono q).trans (le.trans_eq (by ring))

def Supported (A : Family n t) (F X : Family n k) (ε : ℝ) :=
  ∃ P ⊆ X, P ⊆ legal A F ∧ IsPacking t P ∧
    ((A \ covered t P).card:ℝ) ≤ ε*(n:ℝ)^t

def Supply (H : ι → Family n t) (F : Family n k) (ε : ℝ) (q M : ℕ) :=
  ∃ (α : Type) (_ : Fintype α) (D : Die α) (X : α → Family n k),
    Spread D X ((M:ℝ)/(n:ℝ)^(k-t)) ∧ (∀ i, delta t (X i) ≤ q) ∧
      ∀ j, D.prob (fun i => ¬Supported (H j) F (X i) ε) ≤ 1/4

theorem Series.supply (old : Series H J r 1 a p (ε/12)) (weights : ∀ j,
    Weights (H j) F (J j) (v j) C) (ap : 0 ≤ a) (hp : 0 < p) (np : 0 < n) (ep : 0 < ε)
    (le : density (k.choose t) a r ≤ ε/12)
    (bound : r*charge k t n p ≤ ε/12*(n:ℝ)^t)
    {M : ℕ} (wide : (2:ℝ)^r*p ≤ (M:ℝ)/(n:ℝ)^(k-t)) : Supply H F ε r M := by
  obtain ⟨α,inst,D,X,P,test,size,g⟩ := old.approx ap (by positivity)
  refine ⟨α,inst,D,X,fun T => (test T).trans (pow_le_pow_left₀ (by positivity) wide _),size,?_⟩
  intro j
  let f : α → ℝ := fun i => (H j \ covered t (P j i)).card
  have avg : D.avg f ≤ ε*(n:ℝ)^t/4 := by
    refine (g j).2.trans ?_
    linarith only [bound,mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (n:ℝ)^t)]
  apply le_trans _ (D.tail f (fun _ => Nat.cast_nonneg _) (by positivity) avg)
  apply D.prop
  intro i no
  obtain ⟨pack,ok,seen⟩ := (g j).1 i
  exact lt_of_not_ge fun z => no ⟨_,seen,ok.trans (weights j).good,pack,z⟩

/-- A common spread family supplies a near-perfect packing with high
probability for each member of an arbitrary finite collection of hosts. -/
theorem supply (ht : t < k) (cp : 0 < C) (ep : 0 < ε) :
    ∃ q M : ℕ, 1 ≤ q ∧ 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι]
      (H : ι → Family n t) (F : Family n k),
      (∀ j, ∃ K w, Weights (H j) F K w C) → Supply H F ε q M := by
  have p : 0 < ε/12 := by positivity
  obtain ⟨a,r,ap,al,rp,le,cost⟩ := duration (Nat.choose_pos ht.le) cp p
  obtain ⟨δ,dp,work⟩ := iteration ht.le r 1 p
  obtain ⟨M,big⟩ := exists_nat_gt ((2:ℝ)^r*(a*C))
  have mp : 0 < (M:ℝ) := lt_trans (by positivity) big
  refine ⟨r,M,rp,Nat.cast_pos.mp mp,?_⟩
  filter_upwards [eventually_ge_atTop (2*k),eventually_ge_atTop M,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2*(k-t:ℕ)*C/δ))] with n hn mn price
  intro ι inst H F h
  choose J v weights using h
  have np : 0 < n := by omega
  have wide : (2:ℝ)^r*(a*C/(n:ℝ)^(k-t)) ≤ (M:ℝ)/(n:ℝ)^(k-t) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right big.le (by positivity)
  have cap (j) (B : Face n k) : a*v j B ≤ a*C/(n:ℝ)^(k-t) := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((weights j).cap _) ap.le
  have lim : a*C/(n:ℝ)^(k-t) ≤ 1 := by
    apply (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans
      (wide.trans _)
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast
      (mn.trans (Nat.le_self_pow (show k-t ≠ 0 by omega) n)))
  have pair (j) := (weights j).pairs ht hn cp ((div_le_iff₀' dp).mp price)
  have old := work weights ap.le al (by positivity) lim cap pair
  exact old.supply weights ap.le (by positivity) np ep le (charge_small np cost) wide

end
end Designs.Masks
