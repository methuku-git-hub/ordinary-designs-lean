module

public import OrdinaryDesigns.RetainedRows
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

open Balance Extension Fourier Trimming
variable {A : Family n t} {e : Face n t} {Y : Finset (Fin n)}
  {M : Finset (Finset (Fin n))} {D J : ℕ} {c β : ℝ}

open Trials Signed Reserve Link Poisson
variable {w h : ℕ} {R : Finset (Fin w)} {X S : Finset (Fin w ↪ Fin n)}
  {L C₀ s ν : ℝ}

open Draw

/-- The constants in the incidence bounds are independent of the
density. Only the threshold for n is allowed to depend on it. -/
def Projections (k t : ℕ) :=
  ∃ (b : ℕ) (ε L c : ℝ), k ≤ b ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < L ∧ 0 < c ∧ c ≤ 1 ∧
    4*c*(k-t).factorial ≤ 1 ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ᶠ n : ℕ in atTop,
    ∀ G : Family n t, Counts G b a ε → ProbesAt k b a ε L c G

/-- Deletion with closure. The constant for closure must be fixed
before the size of a tile, and the tolerance before the density. -/
def Deletion (t : ℕ) :=
  ∀ D b : ℕ, 1 ≤ D → t ≤ b → ∀ ε L : ℝ, 0 < ε → 0 < L →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ w : ℕ, ∀ R : Finset (Fin w), t ≤ R.card →
    ∃ ν : ℝ, 0 < ν ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ n : ℕ in atTop,
      pr (univ : Finset (Fin w ↪ Fin n)) (rate n t R s) (fun X =>
        ¬Robust (t := t) R (ν*s*n^t) (fun _ => Retained D b (tick s) ε L C₀) X) ≤ 1/128

theorem lift_robust (ht : t ≤ k) (le : k ≤ b) (hn : k ≤ n) (np : 0 < n)
    (ap : 0 < a) (ep : ε ≤ 1/2) (lp : 0 < L) (cp : 0 < c)
    (cl : 4*c*(k-t).factorial ≤ 1) (large : 1 ≤ J*density k t a)
    (reg : Counts (sample t (points R) X) b a ε)
    (law : ProbesAt k b a ε L c (sample t (points R) X))
    (q : Robust (t := t) R ν (fun _ => Retained D b a ε L C₀) X) :
    Robust (t := t) R ν (Estimates k D J R.card a (a^(k.choose t - 1)) c C₀) X := by
  intro V v sep cost
  obtain ⟨S,i,r⟩ := q _ v sep cost
  rw [union_sample] at r
  exact ⟨S,i,Retained.estimates ht le hn np ap ep lp cp cl large rfl (i.trans v)
    (fun f m g l => sep f (i m) g (i l)) reg law r⟩

theorem pruning (ht : t ≤ k) (prj : Projections k t) (del : Deletion t) :
    Pruning k t := by
  intro D dp
  obtain ⟨b,ε,L,c,le,ep,el,lp,cp,cs,cl,test⟩ := prj
  obtain ⟨C₀,bp,start⟩ := del D b dp (ht.trans le) ε L ep lp
  refine ⟨c,C₀,cp,cs,bp,?_⟩
  filter_upwards [eventually_ge_atTop t] with h he
  intro _ w R eq
  subst h
  obtain ⟨ν,vp,use⟩ := start _ R he
  refine ⟨ν,vp,?_⟩
  intro s₀ pos
  let s := min s₀ 1
  have sp : 0 < s := lt_min pos one_pos
  have ss : s ≤ 1 := min_le_right _ _
  have ap := (half_pos sp).trans_le (tick_large sp.le ss)
  have pp := density_pos ap k t
  obtain ⟨J,big⟩ := exists_nat_gt (1/density k t (tick s))
  have jl := (div_le_iff₀ pp).mp big.le
  refine ⟨s,(tick s)^(k.choose t-1),J,sp,min_le_left _ _,by positivity,?_,?_⟩
  · exact Nat.cast_pos.mp ((by positivity : 0 < 1/density k t (tick s)).trans big)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0,use s sp ss,
    sample_counts b he sp ss (by norm_num : (0:ℝ) < 1/128) ep,
    test _ ap (tick_le _)] with n hn np loss cnt law
  have rp := rate_nonneg n t R sp.le
  have rs := rate_le n t R s
  rw [pr_split _ _ _ (fun X => Counts (sample t (points R) X) b (tick s) ε)]
  apply le_trans _ (by norm_num : (1:ℝ)/128 + 1/128 ≤ 1/64)
  refine add_le_add (le_trans (pr_mono rp rs ?_) loss) (le_trans (pr_mono rp rs ?_) cnt)
  · exact fun X _ q ret => q.1 (lift_robust ht le hn np ap el lp cp cl jl q.2 (law _ q.2) ret)
  exact fun _ _ q => q.2

end
end Designs.Pattern
