module

public import OrdinaryDesigns.WideFragments
public import OrdinaryDesigns.Resources

@[expose] public section
namespace Designs.Sampling
open Finset
open scoped Classical
noncomputable section

variable {n k t H M r D w l J m κ : ℕ} {p : Fin l → Family n k}


def speed (κ t M : ℕ) := 2^(2*κ*(t+2*M))
def cost (κ t M : ℕ) := (2*(16*(2*speed κ t M))^2)^(2*speed κ t M)

theorem cost_pos (κ t M : ℕ) : 1 ≤ cost κ t M := by
  unfold cost speed
  exact Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _)))))

theorem finish_reduction (ht : t ≤ k) (pos : 0 < n) (hl : 0 < l)
    (size : n ≤ 2^(2*κ*m)) (pack : ∀ i, IsPacking t (p i))
    (spread : SmallTests t (cost κ t M) (n^t/D) p)
    {G : Family n k} (frag : Fragments p G (n^t/D)) :
    n^(M*2) * (misses p G t m).card ≤ Fintype.card (Lists n k t m) := by
  have bound := decay (m := m) ht hl (rfl : 2*speed κ t M = 2*speed κ t M)
    (show 1 ≤ speed κ t M from Nat.two_pow_pos _) (le_refl (cost κ t M)) spread pack frag
  have factor : n^t*n^(M*2) ≤ speed κ t M ^ m := by
    rw [speed,← pow_add, ← pow_mul,Nat.mul_comm M]
    have le := Nat.pow_le_pow_left size (t+2*M)
    rw [← pow_mul,Nat.mul_assoc,Nat.mul_comm m,← Nat.mul_assoc] at le
    exact le
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) pos)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ factor).trans (bound.trans
    (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)))

/-- Direct sampling in lists. The cost for small tests is fixed before
the constant in the large tests or the cutoff fraction is specified. -/
theorem two_scales (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hp : 1 ≤ H) (hd : 2 ≤ D) (big : 2^(κ*(2*width H (M*2) D)) < n)
    (hl : 0 < l) (pack : ∀ i, IsPacking t (p i))
    (wide : WideTests t H p) (small : SmallTests t (cost κ t M) (n^t/D) p) :
    Residual.Reliable t κ M (fun G => ∃ i, p i ⊆ G) := by
  let w := width H (M*2) D
  have pos : 2 ≤ n := by have := Nat.two_pow_pos (κ*(2*w)); change 2^(κ*(2*w)) < n at big; omega
  have err := first_reduction ht (by omega : 0 < n) tp hd (rfl : w = width H (M*2) D)
    wide hp hl pack
  rw [pow_mul] at err
  intro m size
  have mw : 2*w < m := by
    by_contra! le
    exact big.not_ge (size.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : w ≤ m)
  have len : n ≤ 2^(2*κ*s) := by
    apply size.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine two_trials (appendLists n k t w s) (pos.trans (Nat.le_self_pow (by omega : M ≠ 0) _))
    _ _ err ?_
  intro x hx
  have frag : Fragments p (seen x) (n^t/D) := by simpa using hx
  have last := finish_reduction ht (by omega) hl len pack small frag
  rw [pow_mul] at last
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) last
  intro y hy
  simp only [mem_filter,mem_univ,true_and,misses] at hy ⊢
  rintro ⟨i,hi⟩
  exact hy ⟨i,hi.trans (seen_append x y)⟩

end
end Designs.Sampling
