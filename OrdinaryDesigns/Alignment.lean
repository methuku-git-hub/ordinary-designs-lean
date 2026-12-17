module

public import OrdinaryDesigns.Colored
public import OrdinaryDesigns.Fragments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l : ℕ} {p : Fin l → Family n k}

def WideTests (t H : ℕ) (p : Fin l → Family n k) : Prop :=
  ∀ U : Family n k, (n^d k t)^U.card * (univ.filter fun j => U ⊆ p j).card ≤ H^U.card*l

abbrev Labels (n k l w : ℕ) := Fin l × Color n k w

def width (H M D : ℕ) := H * ((2*(16*D)^2)^D * 2^(D*(M*2)))
def penalty (n M r D : ℕ) := 8*r*D*n^M

theorem width_pos (hH : 1 ≤ H) (hd : 1 ≤ D) (M : ℕ) : 0 < width H M D := by
  unfold width
  exact Nat.mul_pos hH (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos (Nat.mul_pos (by decide) hd)))) (Nat.two_pow_pos _))

theorem aligned_color_count (U : Family n k) (a : Color n k w) :
    w^U.card * (univ.filter (fun c : Color n k w => ∀ T ∈ U, a T = c T)).card ≤
      Fintype.card (Color n k w) := by
  let F := univ.filter (fun c : Color n k w => ∀ T ∈ U, a T = c T)
  let write (x : (↥U → Fin w) × Color n k w) : Color n k w :=
    fun T => if h : T ∈ U then x.1 ⟨T,h⟩ else x.2 T
  have ne : ((univ : Finset (↥U → Fin w)) ×ˢ F).card ≤ (univ : Finset (Color n k w)).card := by
    apply card_le_card_of_injOn write (fun _ _ => mem_univ _)
    intro x hx y hy eq
    apply Prod.ext
    · funext T
      simpa only [write,dite_eq_left T.property] using congrFun eq T.val
    funext T
    by_cases h : T ∈ U
    · exact ((mem_filter.mp (mem_product.mp hx).2).2 T h).symm.trans
        ((mem_filter.mp (mem_product.mp hy).2).2 T h)
    simpa only [write,dite_eq_right h] using congrFun eq T
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_univ] at ne
  exact ne

theorem wide_factor (hr : 0 < r) (hn : n ≤ r) (hd : 0 < D) {j : ℕ} (large : r / D < j) :
    2^r * penalty n M r D ^ 2 * B n k t^j * H^j ≤
      (n^d k t)^j * width H M D ^ j := by
  have le := spread_factor (n := n) (k := k) (t := t) hr hd
    (le_refl ((2*(16*D)^2)^D)) large
  have len : n ≤ D*j := hn.trans ((Nat.div_lt_iff_lt_mul hd |>.mp large).le.trans_eq
    (Nat.mul_comm j D))
  have factor : (n^M)^2 ≤ (2^(D*(M*2)))^j := by
    rw [← pow_mul,← pow_mul,Nat.mul_right_comm D]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) len)) _ |>.trans_eq (pow_mul _ _ _).symm
  unfold width penalty
  calc
    _ = (2^r * (8*r*D)^2 * B n k t^j) * (n^M)^2 * H^j := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul le factor)).trans_eq (by
      simp only [mul_pow]; ring)

theorem aligned_spread (pos : 0 < n) (hr : 0 < r) (hn : n ≤ r) (hd : 0 < D)
    (hw : w = width H M D) (hp : WideTests t H p)
    (S U : Family n k) (a : Color n k w) (large : r / D < U.card) :
    2^r * penalty n M r D ^ 2 * B n k t^U.card *
      (univ.filter fun j : Labels n k l w => aligned S (p j.1) a j.2 = U).card ≤
      Fintype.card (Labels n k l w) := by
  let A := univ.filter (fun i => U ⊆ p i)
  let C := univ.filter (fun c : Color n k w => ∀ T ∈ U, a T = c T)
  have sub : (univ.filter fun j : Labels n k l w => aligned S (p j.1) a j.2 = U) ⊆ A ×ˢ C := by
    intro j hj
    have eq := (mem_filter.mp hj).2
    have mem (T) (ht : T ∈ U) : T ∈ aligned S (p j.1) a j.2 := eq.symm ▸ ht
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun _ h =>
      (mem_inter.mp (mem_filter.mp (mem _ h)).1).2⟩,
      mem_filter.mpr ⟨mem_univ _,fun T ht => (mem_filter.mp (mem T ht)).2⟩⟩
  let L := 2^r * penalty n M r D ^ 2 * B n k t^U.card
  apply (Nat.mul_le_mul_left L (card_le_card sub)).trans
  rw [card_product,Fintype.card_prod,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := U.card)
    (Nat.pow_pos pos : 0 < n^d k t))
  have e : L*H^U.card ≤ (n^d k t)^U.card * w^U.card := hw.symm ▸ wide_factor hr hn hd large
  calc
    _ = L * ((n^d k t)^U.card * A.card) * C.card := by ring
    _ ≤ L * (H^U.card*l) * C.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hp U))
    _ = L*H^U.card * (l*C.card) := by ring
    _ ≤ (n^d k t)^U.card * w^U.card * (l*C.card) := Nat.mul_le_mul_right _ e
    _ = (n^d k t)^U.card * (l * (w^U.card*C.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (aligned_color_count U a))

end
end Designs.Sampling
