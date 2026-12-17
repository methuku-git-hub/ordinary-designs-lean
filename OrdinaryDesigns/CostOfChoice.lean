module

public import OrdinaryDesigns.CleanStars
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

theorem History.heavy (h : History (active G D (kill G R Y) a γ τ) U past)
    (cnt : Counts G b a ε) (el : ε ≤ 1/2) (tb : t ≤ b) (bn : b ≤ n)
    (ap : 0 < a) (al : a ≤ 1) :
    Heavy G (damage D (kill G R Y) U) U a := by
  intro S j
  have inc : kill G R Y S ⊆ damage D (kill G R Y) U :=
    fun _ m => mem_union_right _ (mem_biUnion.mpr ⟨S,j,m⟩)
  have pos := fun e => (weights G ap al e).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (mono pos (star_incl inc S)) (by positivity))
  rcases (h.max_size j).eq_or_lt with l|l
  · let e : Face n t := ⟨S,l⟩
    have m : e ∈ starRows (kill G R Y S) S := mem_filter.mpr
      ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_singleton_self _⟩),Subset.refl _⟩
    have q : a ≤ charged G a e := by
      unfold charged; split
      · exact al
      exact le_rfl
    have fp : (1:ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos t
    rw [reference,l,Nat.sub_self,pow_zero,mul_one]
    exact (le_mul_of_one_le_left ap.le (by linarith : 1 ≤ 2*(t.factorial:ℝ))).trans
      (mul_le_mul_of_nonneg_left (q.trans (single_le_sum (fun e _ => pos e) m)) (by positivity))
  exact heavy_kill cnt el tb bn ap al le_rfl R Y l

theorem clean_survivor
    (j : e ∈ G \ damage D (kill G R Y) U) : Live U e.val := by
  intro S i l
  obtain ⟨g,r⟩ := mem_sdiff.mp j
  apply r
  exact mem_union_right _ (mem_biUnion.mpr ⟨S,i,mem_union_left _
    (mem_union_left _ (mem_filter.mpr ⟨g,l⟩))⟩)

end
end Designs.Prune
