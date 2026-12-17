module

public import OrdinaryDesigns.MarkRestriction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Trials
open Finset Sampling
open scoped Classical
noncomputable section

variable {n k t J w m : ℕ} {T : Family n k}

open Pattern Poisson Real Filter
variable {D q H a b : ℕ} {U : Finset (Fin w)} {G : Family n t} {F : Family n k}
  {R : Finset (Family n t) → Family n t → Prop} {p x θ s : ℝ}

open Signed Residual
variable {E : ℕ} {I X : Finset (Fin w ↪ Fin n)} {δ : ℝ}

variable {budget σ ν r ε η μ : ℝ}

/-- A reference host at density 1-exp(-r) containing all the placements.
It can be chosen after the set of placements is observed. -/
def Background (t b : ℕ) (r ε : ℝ) (X : Finset (Fin w ↪ Fin n)) :=
  ∃ V : Family n t, sample t (points univ) X ⊆ V ∧ Uniform V b (tick r) ε

theorem host_high (size : t ≤ U.card) (sp : 0 < s) (tp : 0 < θ)
    (rp : 0 < r) (rs : r ≤ 1) (ep : 0 < ε) (small : 2^w*(s/θ) ≤ r/2) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, pr (univ : Finset (Fin w ↪ Fin n)) (sampleRate n t U s θ)
      (fun X => ¬Background t b r ε X) ≤ 1/32 := by
  have le : t ≤ (univ : Finset (Fin w)).card := size.trans (card_le_univ _)
  filter_upwards [eventually_ge_atTop w,reference_sample b le rp.le rs
    (by norm_num : (0:ℝ) < 1/32) ep] with n hn sure
  apply le_trans (up_rate (div_nonneg (rate_nonneg n t U sp.le) tp.le)
    (rate_dominated hn size sp.le tp rp.le rs small) (rate_le _ _ _ _) univ ?_)
  · exact le_trans (pr_mono (rate_nonneg _ _ _ rp.le) (rate_le _ _ _ _)
      (fun X _ no h => no ⟨_,Subset.refl _,h⟩)) sure
  intro S T sub bad good
  obtain ⟨V,i,a⟩ := good
  refine bad ⟨V,?_,a⟩
  intro e h
  obtain ⟨f,m,k⟩ := (mem_filter.mp h).2
  exact i (mem_filter.mpr ⟨mem_univ _,f,sub m,k⟩)

theorem degree_extensions (ht : 1 ≤ t) (V : Family n t) (U : Face n (t-1)) :
    degree V U.val ≤ (extensions V U.val {U.val}).card := by
  apply le_trans _ (card_image_le (f := fun x => insert x U.val))
  apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e => Subtype.ext e)
  intro e m
  obtain ⟨a,sub⟩ := mem_filter.mp m
  have b : (e.val \ U.val).card = 1 := by
    rw [card_sdiff_of_subset sub,e.property,U.property]
    omega
  obtain ⟨x,c⟩ := card_eq_one.mp b
  have ins : insert x U.val = e.val := by
    rw [← singleton_union,← c,sdiff_union_of_subset sub]
  have u : x ∉ U.val := (mem_sdiff.mp (show x ∈ e.val \ U.val by rw [c]; simp)).2
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,u⟩,?_⟩,ins⟩
  intro S h
  rw [mem_singleton.mp h,ins]
  exact mem_image.mpr ⟨e,a,rfl⟩

theorem uniform_delta {V : Family n t} (ht : 1 ≤ t)
    (rp : 0 < r) (ep : 0 < ε) (test : Uniform V t (tick r) ε) :
    (delta (t-1) V:ℝ) ≤ (r + 2*ε)*n := by
  rcases (univ : Family n (t-1)).eq_empty_or_nonempty with no|ne
  · rw [delta,no,sup_empty,Nat.bot_eq_zero,Nat.cast_zero]; positivity
  obtain ⟨e,_,eq⟩ := exists_mem_eq_sup _ ne (fun e => degree V e.val)
  have a := (test e.val (by rw [e.property]; omega) {e.val}
    (by simp [valid,e.property,Nat.sub_add_cancel ht])).2
  rw [card_singleton,pow_one] at a
  rw [delta,eq]
  apply ((Nat.cast_le.mpr (degree_extensions ht V e)).trans a).trans
  exact mul_le_mul (by linarith [tick_small r]) (by exact_mod_cast
    (show (fresh e.val).card ≤ n by simpa using card_le_univ (fresh e.val)))
      (Nat.cast_nonneg _) (by positivity)

theorem thin_host (ht : 1 ≤ t) (rp : 0 < r) (ep : 0 < ε)
    (pay : r+2*ε ≤ η) (test : Background t t r ε X) :
    (delta (t-1) (sample t (points univ) X) : ℝ) ≤ η*n := by
  obtain ⟨V,i,m⟩ := test
  apply le_trans _ ((uniform_delta ht rp ep m).trans
    (mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _)))
  exact Nat.cast_le.mpr (Finset.sup_le fun e _ =>
    (degree_mono i e.val).trans (degree_le_delta _ _))

end
end Designs.Trials
