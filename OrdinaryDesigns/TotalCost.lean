module

public import OrdinaryDesigns.DamageBudget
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

theorem Plan.cost (p : Plan t b C γ ε τ ρ r ξ η L) (cp : 0 < C) (gp : 0 < γ)
    (al : a ≤ 1) (h : History (active G D K a γ τ) U past)
    (low : LowCosts (lows t U) K (charged G a) v a C ξ)
    (high : Tops K (charged G a) C) (pair : RowBound G b a r η) :
    mass (charged G a) (damage D K U) ≤
      2 * factor C L * mass (charged G a) D := by
  have lp := p.lp
  have f : 0 < factor C L := by unfold factor; positivity
  have ap := low.density
  let w := charged G a
  let W := damage D K U
  have top := (h.higher ap al p.small).total ap p.pos (weights G ap al) pair
    p.rate p.rowError gp p.shrink p.scale
    (η := 1/(2*(factor C L*C))) (by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < factor C L*C)).mp
      apply p.absorb.trans_eq
      field_simp
      norm_num)
  have q : mass w (layer t U) ≤ 1/(2*(factor C L*C))*mass w W :=
    top.trans (mul_le_mul_of_nonneg_left (damaged_count ap al G W) (by positivity))
  have l := (h.damage_bound low al high p.low p.lp).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left q cp.le)) f.le)
  have h' : factor C L*(C*(1/(2*(factor C L*C))*mass w W)) = mass w W/2 := by
    field_simp
  rw [mul_add,h'] at l
  change mass w W ≤ _ + mass w W/2 at l
  change mass w W ≤ _
  linarith only [l]

theorem Plan.low_stopped (p : Plan t b C γ ε τ ρ r ξ η L)
    (h : Stopped (active G D K a γ τ) U)
    (ap : 0 < a) (l : I.card < t) (v : Live U I) :
    mass (charged G a) (starRows (damage D K U) I) ≤ ε * reference t a I := by
  have lt : mass (charged G a) (starRows (damage D K U) I) < τ I.card * reference t a I :=
    lt_of_not_ge fun q => h _ v (Or.inl ⟨l,q⟩)
  exact lt.le.trans (mul_le_mul_of_nonneg_right ((p.small _).trans p.ceiling)
    (by unfold reference; positivity))

theorem root_stopped (h : Stopped (active G D K a γ τ) U)
    (v : Live U e.val) :
    ∑ u ∈ G \ (G \ damage D K U), influence G a e u ≤ γ := by
  have eq : G \ (G \ damage D K U) = G ∩ damage D K U := by
    ext u
    constructor
    · intro q
      obtain ⟨a,b⟩ := mem_sdiff.mp q
      exact mem_inter.mpr ⟨a,by_contra fun d => b (mem_sdiff.mpr ⟨a,d⟩)⟩
    intro q
    obtain ⟨a,b⟩ := mem_inter.mp q
    exact mem_sdiff.mpr ⟨a,fun j => (mem_sdiff.mp j).2 b⟩
  rw [eq]
  exact le_of_not_ge fun q => h _ v (Or.inr ⟨e,rfl,q⟩)

end
end Designs.Prune
