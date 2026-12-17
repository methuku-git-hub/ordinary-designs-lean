module

public import OrdinaryDesigns.StarScale
public import OrdinaryDesigns.AdjacentTail
public import OrdinaryDesigns.PairTail
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Thin
open Finset Balance
open scoped Classical
noncomputable section

variable {n k t m : ℕ} {G : Family n t} {F : Family n k} {w : Face n k → ℝ}

open Real

variable {κ M s : ℕ} {a : ℝ}

variable {L : ℕ}

theorem both_stars {x : Lists n k t m} {z : Bits n t m}
    (u : 2*L*m*delta (t-1) (marked G a x z) ≤ n)
    (l : 2*L*m*delta (t-1) (marked G (-a) x z) ≤ n) :
    L*m*delta (t-1) (atypical G a x z) ≤ n := by
  apply (Nat.mul_le_mul_left _ (delta_union _ _ _)).trans
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at u l ⊢
  omega

theorem sparse_bound (M t : ℕ) (lp : 0 < L) (nz : a ≠ 0) :
    ∃ m₀ n₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ n₀, ∀ k : ℕ, t ≤ k → 1 ≤ t → k ≤ n →
    ∀ {G : Family n t} {F : Family n k} {w : Face n k → ℝ}, Balanced G F w →
    prob w (fun (x : Lists n k t m) z => ¬L*m*delta (t-1) (atypical G a x z) ≤ n) ≤
      error n M := by
  have l : 0 < 2*L := by omega
  obtain ⟨m₁,n₁,up⟩ := choose_star (M+1) t l nz
  obtain ⟨m₂,n₂,down⟩ := choose_star (M+1) t l (neg_ne_zero.mpr nz)
  refine ⟨m₁+m₂,n₁+n₂+2,?_⟩
  intro m hm n hn k ht tp big G F w law
  apply loose_union (by omega) law _
    (up m (by omega) n (by omega) k ht tp big law)
    (down m (by omega) n (by omega) k ht tp big law)
  exact fun x z bad => or_iff_not_imp_left.mpr fun h s => bad (both_stars (not_not.mp h) s)

/-- Tests on the exposed sample, with multiplicities at labelled positions. -/
structure Control (G : Family n t) (L C J : ℕ) (a : ℝ)
    (x : Lists n k t m) (z : Bits n t m) : Prop where
  small : L*m*delta (t-1) (atypical G a x z) ≤ n
  neighbors : close J (atypical G a x z) x z
  pairs : Codegrees C x z

theorem inexpensive (k t κ M : ℕ) (lp : 0 < L) (nz : a ≠ 0) :
    ∃ J m₀ n₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ n₀, t < k → 1 ≤ t → n ≤ 2^(κ*m) → m^2 ≤ n →
    ∀ {G : Family n t} {F : Family n k} {w : Face n k → ℝ}, Balanced G F w →
    prob w (fun (x : Lists n k t m) z => ¬Control G L (cap t (M+2)) J a x z) ≤
      error n M := by
  obtain ⟨m₁,n₁,star⟩ := sparse_bound (M+1) t lp nz
  obtain ⟨J,m₂,near⟩ := neighbor_bound k t κ (M+2) nz
  obtain ⟨n₂,num⟩ := exists_nat_gt (exp (2*(b k t:ℝ)*d k t))
  refine ⟨J,m₁+m₂+1,n₁+n₂+2*k+2,?_⟩
  intro m hm n hn hk tp sz short G F w law
  have big : 2*(b k t:ℝ)*d k t ≤ log n :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega : 0 < n))).mpr (num.le.trans (Nat.cast_le.mpr (by omega)))
  have adjacent := near m (by omega) n (by omega) hk.le (by omega) sz law
  have codeg := pair_bound hk (by omega) (by omega) law short big (M+2)
  have second := loose_union (by omega) law (E := fun (x : Lists n k t m) z =>
    ¬close J (atypical G a x z) x z ∨ ¬Codegrees (cap t (M+2)) x z)
    (fun _ _ h => h) (M := M+1) adjacent codeg
  apply loose_union (by omega) law _
    (star m (by omega) n (by omega) k hk.le tp (by omega) law) second
  intro x z bad
  by_contra! h
  exact bad ⟨h.1,h.2.1,h.2.2⟩

end
end Designs.Thin
