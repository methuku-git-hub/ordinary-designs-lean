module

public import OrdinaryDesigns.TilePartition
public import OrdinaryDesigns.TileInputs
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

/-- Output needed from the deletion rules. Here every root outside the
exceptional sets, including those off A, has many pattern placements. -/
structure Retained (D b : ℕ) (a ε L C₀ : ℝ) (A : Family n t) : Prop where
  closure : Closed A a (3*L) C₀
  rows : ∀ e ∈ A, Supply A b a ε e
  off : ∃ Z : Family n t, ∃ M : Finset (Finset (Fin n)),
    SmallFaces D t M ∧ D * delta (t-1) Z ≤ n ∧
    ∀ e : Face n t, Live M e.val → e ∉ Z → Supply A b a ε e

/-- A finite incidence estimate on the pair of families before and
after deletion. It has no tile size parameter. -/
def ProbesAt (k b : ℕ) (a ε L c : ℝ) (G : Family n t) : Prop :=
  ∀ A ⊆ G, (∀ e ∈ A, Supply A b a ε e) →
    ∃ (ι : Type) (I : Finset ι) (P : ι → Probe n k t) (w : ι → ℝ),
      Probe.Law I P w A a (2*c*(2*scale n k t t a)) L

theorem scale_lower (ap : 0 < a) (n k t : ℕ) :
    a^(k.choose t - 1) * B n k t ≤ 2*scale n k t t a := by
  have l : B n k t ≤ n^(k-t) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have h : (B n k t:ℝ) ≤ (n:ℝ)^(k-t) := by exact_mod_cast l
  rw [scale,Nat.choose_self]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^(k.choose t-1))).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem Retained.estimates (ht : t ≤ k) (le : k ≤ b) (hn : k ≤ n) (np : 0 < n)
    (ap : 0 < a) (ep : ε ≤ 1/2) (lp : 0 < L) (cp : 0 < c)
    (cl : 4*c*(k-t).factorial ≤ 1) (large : 1 ≤ J*density k t a)
    (gs : G = sample t (points R) X) (sub : S ⊆ X) (sep : DisjointCopies t S)
    (reg : Counts G b a ε) (law : ProbesAt k b a ε L c G)
    (ret : Retained D b a ε L C₀ (sample t (points R) S)) :
    Estimates k D J R.card a (a^(k.choose t - 1)) c C₀
      (S.image (atTile t R)) (S.biUnion (atTile t R)) := by
  rw [union_sample]
  have inc := gs.symm ▸ sample_rows sub t R
  obtain ⟨ι,I,P,p,test⟩ := law _ inc ret.rows
  have up : ε ≤ 1 := by linarith
  have xp := mul_pos (by norm_num : (0:ℝ) < 2) (scale_pos ap np k t t)
  obtain ⟨part,sh,incl⟩ := marked_partition (Subset.refl S) sep R
  apply Probe.Law.estimates ht cp xp ap lp test part sh incl
    (reg.upper_star inc (ht.trans le) (ht.trans hn) up ap) ret.closure
    (scale_lower ap n k t) (reg.upper_degree inc ht le hn up ap)
  · exact fun e m => Supply.lower_degree (ret.rows e m) ht le hn ep ap cl m
  obtain ⟨Z,M,s',z,ext⟩ := ret.off
  exact ⟨Z,M,s',z,fun e i j => Supply.many (ext e i j) ht le hn ep ap large⟩

end
end Designs.Pattern
