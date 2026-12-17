module

public import OrdinaryDesigns.LinkFaces
public import OrdinaryDesigns.LocalService
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l D A : ℕ} {G : Family n t} {S : Finset (Fin n)}
  {F : Family n k} {w : Finset (Fin n) → ℕ}

def bans (A l r : ℕ) (w : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (G : Family n t) (F : Family n k) : Family n l :=
  (through l S (Repair.ban G F ∪ unsafeBlocks A t k w S)).filter fun T =>
    ∀ u : Face n r, u.val ⊆ T.val → u ∈ through r S G

theorem costs (hk : t < k) (hn : 2*(k+t) ≤ n) (ha : A ≤ n)
    (big : 2*D*Request.cost k ≤ A)
    (dense : Dense (Repair.need k t D) G)
    (sparse : Repair.need k t D * delta t F ≤ B n k t)
    (budget : Cap A t w) (sum : Sums k w)
    (e : Face n t) (he : e ∈ G) (s : S ⊆ e.val) :
    D * degree (Repair.ban G F ∪ unsafeBlocks A t k w S) e.val ≤ B n k t := by
  have a := Repair.local_count hk hn dense sparse e he
  have b : 2*D*degree (unsafeBlocks A t k w S) e.val ≤ B n k t := by
    have p : 0 < Request.cost k :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega)
    apply Nat.le_of_mul_le_mul_left _ p
    rw [← Nat.mul_assoc,Nat.mul_comm (Request.cost k)]
    exact (Nat.mul_le_mul_right _ big).trans (unsafe_count hk (by omega) ha budget sum e s)
  have le : degree (Repair.ban G F ∪ unsafeBlocks A t k w S) e.val ≤
      degree (Repair.ban G F) e.val + degree (unsafeBlocks A t k w S) e.val := by
    unfold degree
    rw [filter_union]
    exact card_union_le _ _
  apply (Nat.mul_le_mul_left D le).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at a b
  omega

/-- Bans are imposed only on blocks all of whose link rows are present.
This is essential for the maximum degree bound at absent rows. -/
theorem ban_bound (hk : t < k) (hn : 2*(k+t) ≤ n) (ha : A ≤ n)
    (big : 2*D*Request.cost k ≤ A)
    (dense : Dense (Repair.need k t D) G)
    (sparse : Repair.need k t D * delta t F ≤ B n k t)
    (budget : Cap A t w) (sum : Sums k w) (ht : S.card+r = t) (hl : S.card+l = k) :
    D * delta r (bans A l r w S G F) ≤ B n l r := by
  let Z := bans A l r w S G F
  let E := Repair.ban G F ∪ unsafeBlocks A t k w S
  by_cases hd : D = 0
  · simp [hd]
  have p := Nat.pos_of_ne_zero hd
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le p]
  apply Finset.sup_le
  intro u _
  rw [Nat.le_div_iff_mul_le p,Nat.mul_comm]
  by_cases live : u ∈ through r S G
  · have dj := apart ht live
    obtain ⟨e,he,eq⟩ := (mem_filter.mp live).2
    have le : Z ⊆ through l S E := filter_subset _ _
    apply (Nat.mul_le_mul_left D (degree_mono le u.val)).trans
    rw [through_degree hl E dj,← eq]
    apply (costs hk hn ha big dense sparse budget sum e he
      (show S ⊆ e.val by rw [eq]; exact subset_union_left)).trans
    unfold B d
    rw [show k-t = l-r by omega]
    exact Nat.choose_le_choose _ (by omega)
  have z : (Z.filter fun T => u.val ⊆ T.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T h
    obtain ⟨hT,inc⟩ := mem_filter.mp h
    exact live ((mem_filter.mp hT).2 u inc)
  change D * degree Z u.val ≤ _
  rw [degree,z,card_empty,Nat.mul_zero]
  exact Nat.zero_le _

theorem allowed_block {T : Face n k} {V : Face n l}
    (eq : T.val = S ∪ V.val) (ok : V ∉ bans A l r w S G F)
    (good : ∀ u : Face n r, u.val ⊆ V.val → u ∈ through r S G) :
    T ∈ legal G F ∧ Safe A t w S T := by
  have clean : T ∉ Repair.ban G F ∪ unsafeBlocks A t k w S := fun h =>
    ok (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,T,h,eq⟩,good⟩)
  constructor
  · by_contra h
    exact clean (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  by_contra h
  exact clean (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))

end
end Designs.Link
