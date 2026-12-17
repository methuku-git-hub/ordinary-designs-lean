module

public import OrdinaryDesigns.TileCosts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Prune
open Finset Real Filter Topology Fourier Cut Pattern
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {n k t s b : ℕ} {S T I : Site n} {U V P : Finset (Site n)}
  {G A D Z : Family n t} {e : Face n t} {w : Face n t → ℝ}
  {a C L ξ ε r : ℝ} {τ : ℕ → ℝ} {v : Site n → ℝ} {K : Site n → Family n t}

variable {past : Site n → Finset (Site n)}

variable {E : Family n t} {B : Face n t → Family n t} {u : Face n t}
  {γ η ρ : ℝ}

open Link Reserve

open Trials Signed
variable {m d : ℕ} {R : Finset (Fin m)} {X Y : Finset (Fin m ↪ Fin n)}
  {f g : Fin m ↪ Fin n}

def tilePrice (m t : ℕ) : ℝ := 4*gain m t + (1+2^m)*2 + 4*t.factorial

theorem price_bounds (m t : ℕ) :
    0 < tilePrice m t ∧ 4*gain m t ≤ tilePrice m t ∧ 2^m ≤ tilePrice m t ∧
    1+2^m ≤ tilePrice m t ∧ (1+2^m)*2 ≤ tilePrice m t ∧ 2*t.factorial ≤ tilePrice m t := by
  unfold tilePrice
  have l := gain_one m t
  have p := Nat.cast_nonneg (α := ℝ) t.factorial
  have q : (0:ℝ) ≤ 2^m := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem choice_costs (inc : Y ⊆ X) (sep : DisjointCopies t Y) (tr : t ≤ R.card)
    (ap : 0 < a) (al : a ≤ 1) (xp : 0 < ξ) (el : ε ≤ 1/2)
    (tb : t ≤ b) (bn : b ≤ n) (np : 1 ≤ n)
    (cnt : Counts (sample t (points R) X) b a ε) (pair : LowerPairs t R a ξ X)
    (U : Finset (Site n)) :
    LowCosts (lows t U) (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a)
      (fun S => ∑ f ∈ X, tilesAt R f S) a (tilePrice m t) ξ ∧
    Tops (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a)
      (tilePrice m t) := by
  obtain ⟨cp,gp,p,h,l,c⟩ := price_bounds m t
  have v := weights (sample t (points R) X) ap al
  have upper := cnt.upper_star (Subset.refl _) tb (tb.trans bn) (by linarith) ap
  refine ⟨⟨fun S j => low_size inc sep tr ap al l upper (mem_filter.mp j).2,
    fun S j => heavy_kill cnt el tb bn ap al c R Y (mem_filter.mp j).2,?_,
    enlarge pair.1 ap gp,fun e => (v e).1,fun _ => sum_nonneg fun _ _ => Draw.bit_pos _,
    ap,cp,xp,np⟩,kill_high inc sep tr ap al h⟩
  intro T j S
  apply (below_card _ (fun e => (v e).2)).trans
  apply (Nat.cast_le.mpr ((card_le_card (kill_cross inc (mem_filter.mp j).2 R S)).trans
    (destroyed_size _ _ _ _))).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← charge_sites]
  exact mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)

theorem seed_cost (ap : 0 < a) (al : a ≤ 1) (t : ℕ) (R : Finset (Fin m))
    (Y X : Finset (Fin m ↪ Fin n)) :
    mass (charged (sample t (points R) X) a)
      (sample t (points R) X \ sample t (points R) Y) ≤
      ((X \ Y).card:ℝ) * R.card.choose t := by
  apply (below_card _ (fun e => (weights _ ap al e).2)).trans
  exact_mod_cast initial_damage t R Y X

end
end Designs.Prune
