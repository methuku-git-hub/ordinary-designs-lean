module

public import OrdinaryDesigns.CliqueLabels
public import OrdinaryDesigns.ReferenceSample
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {n k t b : ℕ} {G : Family n t}
  {P : Finset (Finset ι)} {U V E : Finset ι} {x : ι}
  {z f : ι → Fin n} {y : Fin n} {a ε δ : ℝ}

variable {Y : Finset (Fin n)} {w : ℕ} {D : Finset (Fin w)} {s : ℝ}
open Poisson Draw

theorem sample_counts (b : ℕ) (m : t ≤ D.card) (sp : 0 < s) (ss : s ≤ 1)
    (ep : 0 < ε) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, pr (univ : Finset (Fin w ↪ Fin n)) (rate n t D s)
      (fun X => ¬Counts (sample t (points D) X) b (tick s) δ) ≤ ε := by
  have pos := (half_pos sp).trans_le (tick_large sp.le ss)
  obtain ⟨η,p,good⟩ := all_patterns b t pos (tick_le _) dp
  filter_upwards [reference_sample b m sp.le ss ep p,good] with n ok a
  exact le_trans (pr_mono (rate_nonneg _ _ _ sp.le) (rate_le _ _ _ _)
    (fun X _ no h => no (a _ h))) ok

def scale (n k t r : ℕ) (a : ℝ) := a^(k.choose t-r.choose t)*(n:ℝ)^(k-r)

theorem Counts.cliques (h : Counts G b a δ) (small : Y.card ≤ k) (le : k ≤ b)
    (hn : k ≤ n) :
    (1-δ)*scale n k t Y.card a ≤ (completions G k Y).card * ((k-Y.card).factorial:ℝ) ∧
    (completions G k Y).card * ((k-Y.card).factorial:ℝ) ≤ (1+δ)*scale n k t Y.card a := by
  obtain ⟨V,i,_,v⟩ := exists_subsuperset_card_eq (subset_univ Y) small
    (by simpa using hn : k ≤ (univ : Finset (Fin n)).card)
  have inj : Set.InjOn (id : Fin n → Fin n) ↑Y := Function.injective_id.injOn
  have q := h (P := V.powersetCard t) (fun _ p => (mem_powersetCard.mp p).2)
    inj i (v.trans_le le)
  rw [clique_labels inj i,expected,clique_requirements i,v,Nat.cast_mul,image_id] at q
  exact q

theorem Counts.stars (h : Counts G b a δ) (small : Y.card < t) (le : t ≤ b)
    (hn : t ≤ n) :
    (1-δ)*(a*n^(t-Y.card)) ≤ degree G Y * ((t-Y.card).factorial:ℝ) ∧
    degree G Y * ((t-Y.card).factorial:ℝ) ≤ (1+δ)*(a*n^(t-Y.card)) := by
  have eq : (completions G t Y).card = degree G Y := by
    symm
    apply card_bij (fun e _ => e.val)
    · intro e m
      obtain ⟨g,i⟩ := mem_filter.mp m
      refine mem_completions.mpr ⟨e.property,i,?_⟩
      intro u j _
      have r : u = e := Subtype.ext (eq_of_subset_of_card_le j (by rw [u.property,e.property]))
      exact r.symm ▸ g
    · exact fun _ _ _ _ a => Subtype.ext a
    intro W m
    obtain ⟨e,i,r⟩ := mem_completions.mp m
    refine ⟨⟨W,e⟩,mem_filter.mpr ⟨r _ (Subset.refl _) ?_,i⟩,rfl⟩
    exact fun d => small.not_ge (e ▸ card_le_card (show W ⊆ Y from d))
  simpa only [eq,scale,Nat.choose_self,Nat.choose_eq_zero_of_lt small,Nat.sub_zero,pow_one]
    using h.cliques small.le le hn

end
end Designs.Pattern
