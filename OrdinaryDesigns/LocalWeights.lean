module

public import OrdinaryDesigns.RecordPrice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

variable {f g u : Word n t M}

open Polymer
variable {U S : Finset (Word n t M)} {B C : Family n t}

open Real
variable {r c l δ : ℝ}

variable {K H : Family n k} {X : Finset (Tag n t k M)} {γ p η : ℝ}

open Filter Topology Signed
variable {J : ℝ} {h : ℕ}

theorem eventual_heavy (ht : t < k) (M : ℕ) [NeZero M] (lp : 0 < l) (J : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ {n : ℕ} (tiles : Finset (Family n t)), Shape h tiles →
      Heavy M k tiles l J := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((J+2)*t/l)
  have bet := (div_lt_iff₀ lp).mp hm
  filter_upwards [eventually_ge_atTop ((m+1)*(k-t))] with h large
  intro n tiles sh f a
  obtain ⟨T,z,v⟩ := mem_biUnion.mp a
  obtain ⟨Y,e,rfl⟩ := sh T z
  have w := min_weight ht.le (Nat.succ_pos m) (large.trans_eq e.symm) v
  have tr : (0:ℝ) < t := Nat.cast_pos.mpr (by
    by_contra h
    have t0 : t = 0 := by omega
    rw [show t*wt f = 0 from (congrArg (· * wt f) t0).trans (zero_mul _)] at w
    omega)
  have co : (m:ℝ)+1 ≤ t*(wt f:ℝ) := by exact_mod_cast w
  apply (mul_le_mul_iff_left₀ tr).mp
  nlinarith [mul_le_mul_of_nonneg_right co lp.le]

theorem atom_supported {T : Family n t} (a : f ∈ localWords M k T) : supp f ⊆ T := by
  intro e m
  exact by_contra fun z => mem_supp.mp m ((mem_code.mp (mem_filter.mp a).1).1 e z)

theorem light_of_tiles (sep : SeparateTiles tiles) (dp : 0 ≤ δ)
    (small : ∀ T ∈ tiles, ∑ f ∈ localWords M k T, activity l f ≤ δ) :
    Light M k tiles l δ := by
  intro e
  let F := (atoms M k tiles).filter fun f => e ∈ supp f
  rcases eq_empty_or_nonempty F with z|ne
  · change ∑ f ∈ F, _ ≤ _
    rw [z,sum_empty]
    exact dp
  obtain ⟨f,m⟩ := ne
  obtain ⟨a,j⟩ := mem_filter.mp m
  obtain ⟨T,mT,b⟩ := mem_biUnion.mp a
  have sub : F ⊆ localWords M k T := by
    intro g h
    obtain ⟨i,v⟩ := mem_filter.mp h
    obtain ⟨C,z,c⟩ := mem_biUnion.mp i
    have eq : C = T := by_contra fun nz => disjoint_left.mp (sep C z T mT nz)
      (atom_supported c v) (atom_supported b j)
    exact eq ▸ c
  apply le_trans _ (small T mT)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun g _ _ => act_pos l g)
  exact sum_le_sum fun g _ => by unfold activity; linarith [exp_pos (-(l*wt g))]

theorem eventual_light (ht : t < k) (tp : 1 ≤ t) (M : ℕ) [NeZero M] (lp : 0 < l)
    (dp : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, ∀ {n : ℕ} (tiles : Finset (Family n t)), Shape h tiles →
      SeparateTiles tiles → Light M k tiles l δ := by
  have kp : 0 < k := by omega
  let u := l/(2*k*t)
  have up : 0 < u := by unfold u; positivity
  have budget : 2*k*t*u ≤ l := (mul_div_cancel₀ l (by positivity : (2*(k:ℝ)*t) ≠ 0)).le
  filter_upwards [large_tile k t M up lp dp] with h h0
  intro n tiles sh sep
  apply light_of_tiles sep dp.le
  intro T m
  obtain ⟨Y,e,rfl⟩ := sh T m
  subst h
  apply (tile_rate M ht h0.1 up budget h0.2.1).trans
  apply le_trans _ h0.2.2.2.1
  unfold tolerance
  have nn := rate_pos t M u Y.card
  nlinarith only [mul_nonneg (show 0 ≤ 2*exp 1-1 by linarith [add_one_le_exp 1])
    (show 0 ≤ (Y.card:ℝ)*rate t M u Y.card from mul_nonneg (Nat.cast_nonneg _) nn)]

end
end Designs.Fourier
