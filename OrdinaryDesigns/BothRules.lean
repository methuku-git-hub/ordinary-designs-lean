module

public import OrdinaryDesigns.DeletionRules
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

theorem History.earlier (h : History (active G D K a γ τ) U past)
    (m : S ∈ U) (i : I ⊂ S) :
    mass (charged G a) (starRows (damage D K (past S)) I) ≤ τ I.card * reference t a I :=
  le_of_not_ge fun l => h.first S m I i (Or.inl
    ⟨(card_lt_card i).trans_le (h.max_size m),l⟩)

theorem History.lower (h : History (active G D K a γ τ) U past) (ap : 0 < a) (al : a ≤ 1) :
    LowRun (lows t U) (fun S => lows t (past S)) (upperDamage D K U) K (charged G a) a τ := by
  have p := fun e => (weights G ap al e).1
  refine ⟨fun S m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,?_,?_,?_,?_,?_⟩
  · intro S m T j
    exact (h.chain S (mem_filter.mp m).1 T (mem_filter.mp j).1).imp
      (lows_mono t) (lows_mono t)
  · exact fun _ m => lows_mono _ (h.inc _ (mem_filter.mp m).1)
  · exact fun _ m _ i => h.live _ (mem_filter.mp m).1 _ (mem_filter.mp i).1
  · intro S m
    obtain ⟨j,l⟩ := mem_filter.mp m
    rcases h.fired _ j with q|⟨e,rfl,_⟩
    · exact q.2.trans (mono p (star_incl (h.cover (h.inc _ j)) _))
    exact (l.ne e.property).elim
  intro S m I d
  have sub : (lows t (past S)).biUnion K ⊆ damage D K (past S) :=
    (biUnion_subset_biUnion_of_subset_left K (filter_subset _ _)).trans subset_union_right
  exact (mono p (star_incl sub _)).trans (h.earlier (mem_filter.mp m).1 d)

theorem History.higher (h : History (active G D K a γ τ) U past) (ap : 0 < a)
    (al : a ≤ 1) (ts : ∀ j, τ j ≤ ρ) :
    HighRun G (layer t U) (G ∩ damage D K U)
      (fun e => G ∩ damage D K (past e.val)) a γ ρ := by
  have inc : ∀ e ∈ layer t U, e.val ∈ U := fun _ h => (mem_filter.mp h).2
  have mono' {S T : Site n} (i : past S ⊆ past T) :
      G ∩ damage D K (past S) ⊆ G ∩ damage D K (past T) :=
    inter_subset_inter (Subset.refl G) (damage_mono _ _ i)
  refine ⟨inter_subset_left,?_,?_,?_,?_⟩
  · intro e m u i
    exact (h.chain _ (inc e m) _ (inc u i)).imp mono' mono'
  · exact fun _ m => inter_subset_inter (Subset.refl G) (damage_mono _ _ (h.inc _ (inc _ m)))
  · intro e m
    rcases h.fired _ (inc e m) with l|⟨f,eq,l⟩
    · exact (l.1.ne e.property).elim
    exact (show f = e from Subtype.ext eq) ▸ l
  intro e m I i
  have eq : degree (G ∩ damage D K (past e.val)) I =
      (G ∩ starRows (damage D K (past e.val)) I).card := by
    unfold degree
    congr 1
    ext u
    simp only [mem_filter,starRows,mem_inter,and_assoc]
  rw [eq]
  exact ((damaged_count ap al G _).trans (h.earlier (inc e m) i)).trans
    (mul_le_mul_of_nonneg_right (ts _) (by unfold reference; positivity))

end
end Designs.Prune
