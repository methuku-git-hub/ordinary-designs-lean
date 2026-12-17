module

public import OrdinaryDesigns.StableSurvivors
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

variable {N b' : ℕ} {δ x y q ν C₀ Λ : ℝ}

open Draw Poisson

theorem combine {α : Type} {A : Finset α} {p : ℝ} (hp : 0 ≤ p) (hs : p ≤ 1)
    {F H J T : Finset α → Prop}
    (f : pr A p (fun X => ¬F X) ≤ 1/512)
    (h : pr A p (fun X => ¬H X) ≤ 1/512)
    (j : pr A p (fun X => ¬J X) ≤ 1/512)
    (use : ∀ X, F X → H X → J X → T X) :
    pr A p (fun X => ¬T X) ≤ 1/128 := by
  rw [pr_split _ _ _ F,pr_split _ _ (fun X => ¬T X ∧ F X) H]
  apply le_trans _ (by norm_num : (1:ℝ)/512 + 1/512 + 1/512 ≤ 1/128)
  refine add_le_add (add_le_add (le_trans (pr_mono hp hs ?_) j)
    (le_trans (pr_mono hp hs ?_) h)) (le_trans (pr_mono hp hs ?_) f)
  · exact fun X _ h y => h.1.1 (use X h.1.2 h.2 y)
  · exact fun _ _ z => z.2
  exact fun _ _ z => z.2

/-- Uniform deletion and closure for independent placements. The
closure constant is chosen before m and R. The tolerance is chosen
before the density. -/
theorem deletion (tp : 1 ≤ t) : Deletion t := by
  intro N b' np tb' ε Λ ep lp
  let b := max b' (3*t)
  have sb : b' ≤ b := le_max_left _ _
  have tb := tb'.trans sb
  have big : 3*t ≤ b := le_max_right _ _
  obtain ⟨δ,γ,x,setup⟩ := tolerances t b np ep
  have f : (1:ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨ξ₀,C₀,xp,cp,close⟩ := closure t (by linarith : (4:ℝ) ≤ 4*t.factorial)
    (by positivity : 0 < 3*Λ)
  refine ⟨C₀,cp,?_⟩
  intro m R tr
  obtain ⟨τ,ρ,r,ξ,η,L,p⟩ := plan t b (price_bounds m t).1 setup.gp setup.xp
  have u := unitCost_pos t tr p.lp
  let ν := (1/2)/unitCost t R L
  have vp : 0 < ν := by unfold ν; positivity
  have cost : unitCost t R L * ν < 1 := by
    unfold ν
    rw [mul_div_cancel₀ _ u.ne']
    norm_num
  refine ⟨ν,vp,?_⟩
  intro s sp ss
  have ap := (half_pos sp).trans_le (tick_large sp.le ss)
  have sa : s ≤ 2*tick s := by linarith [tick_large sp.le ss]
  have budget : (0:ℝ) < 1/512 := by norm_num
  have dl := setup.dl.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  filter_upwards [eventually_ge_atTop b,sample_counts b tr sp ss budget setup.dp,
    lower_pairs tr sp ss p.tolerance budget,lower_pairs tr sp ss xp budget,
    row_bound t big ap (tick_le _) dl p.rate p.rowError] with n bn cnt left right row
  apply combine (rate_nonneg _ _ _ sp.le) (rate_le _ _ _ _) cnt left right
  intro X counts pair cl
  have a : ClosureAt (sample t (points R) X) (tick s) Λ C₀ :=
    fun _ i h l => close (tp.trans (tb.trans bn)) ap i h l cl.2
  exact p.robust setup tp tb sb bn ap (tick_le _) sa tr vp cost counts a pair (row _ counts)

theorem pruning (ht : t ≤ k) (tp : 1 ≤ t) (probes : Projections k t) : Pruning k t :=
  Pattern.pruning ht probes (deletion tp)

end
end Designs.Prune
