module

public import OrdinaryDesigns.SmallLayers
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

variable {j N : ℕ} {δ : ℝ}

theorem Heavy.empty_free (heavy : Heavy G D U a) (ap : 0 < a) (al : a ≤ 1)
    (budget : 2*t.factorial*mass (charged G a) D < a*n^t) :
    ∅ ∉ U := by
  intro m
  have h := heavy ∅ m
  rw [reference,card_empty,Nat.sub_zero] at h
  exact budget.not_ge (h.trans (mul_le_mul_of_nonneg_left
    (mono (fun e => (weights G ap al e).1) (filter_subset _ _)) (by positivity)))

theorem Heavy.exceptional (heavy : Heavy G D U a) (light : Light G D U a ε)
    (ap : 0 < a) (al : a ≤ 1) (np : 1 ≤ n) (small : N * starPrice t * ε ≤ 1)
    (tp : 1 ≤ t) (budget : 2*t.factorial*mass (charged G a) D < a*n^t) :
    SmallFaces N t (lows t (minimal U)) ∧ N * delta (t-1) (layer t (minimal U)) ≤ n := by
  refine ⟨⟨?_,?_⟩,heavy.delta_bound light ap al np small tp le_rfl⟩
  · intro S h
    obtain ⟨i,l⟩ := mem_filter.mp h
    exact ⟨nonempty_iff_ne_empty.mpr fun e => heavy.empty_free ap al budget (e ▸ min_subset i),l⟩
  intro j p l
  rw [layer_lows _ l]
  exact heavy.delta_bound light ap al np small p l.le

theorem remaining (G D : Family n t) (ap : 0 < a) (al : a ≤ 1) (S : Site n) :
    (degree G S : ℝ) ≤ degree (G \ D) S + mass (charged G a) (starRows D S) := by
  have q : starRows G S ⊆ starRows (G \ D) S ∪ starRows D S := by
    intro e m
    obtain ⟨i,j⟩ := mem_filter.mp m
    by_cases l : e ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨l,j⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨i,l⟩,j⟩)
  have p := fun e => (weights G ap al e).1
  rw [← star_weight G a S,← star_degree (G \ D)]
  exact ((mono p q).trans (union_mass p _ _)).trans
    (add_le_add (below_card _ fun e => (weights G ap al e).2) le_rfl)

theorem Light.thick (light : Light G D U a ε)
    (cnt : Counts G b a δ) (dl : δ ≤ 1/2) (tb : t ≤ b) (bn : b ≤ n)
    (ap : 0 < a) (al : a ≤ 1) (small : 4*t.factorial*ε ≤ 1)
    (live : ∀ e ∈ G \ D, Live U e.val) :
    Thick (G \ D) a (4*t.factorial) := by
  intro S m ne
  have l := (mem_filter.mp m).2
  obtain ⟨e,j⟩ := ne
  obtain ⟨u,s⟩ := mem_filter.mp j
  have q := (remaining G D ap al S).trans
    (add_le_add le_rfl (light S l (live_down (live _ u) s)))
  have r := (half_star cnt dl tb bn ap l).trans
    (mul_le_mul_of_nonneg_left q (by positivity))
  linarith only [r,mul_le_mul_of_nonneg_right small (by unfold reference; positivity :
    0 ≤ reference t a S)]

end
end Designs.Prune
