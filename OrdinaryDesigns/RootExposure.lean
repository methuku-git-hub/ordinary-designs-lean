module

public import OrdinaryDesigns.RootSites
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Pattern
open Finset Real Draw Filter Topology
open scoped BigOperators Classical
noncomputable section

variable {α ι : Type} {A : Finset α} {I : Finset ι} {V : ι → Finset α}
  {P : ι → Finset α → Prop} {p a s δ C : ℝ} {n : ℕ}

variable {t h b : ℕ} {H : α → Finset (Fin n)} {G : Family n t}
  {U Y : Finset (Fin n)} {S : Finset (Finset (Fin n))} {x : Fin n} {u ρ : ℝ}

def reads (A : Finset α) (H : α → Finset (Fin n))
    (S : Finset (Finset (Fin n))) (x : Fin n) := S.biUnion (rates A H x)

theorem uses_reads (A : Finset α) (H : α → Finset (Fin n))
    (U : Finset (Fin n)) (S : Finset (Finset (Fin n))) :
    Uses (fresh U) (reads A H S) (fun x => allHit (rates A H x) S) := by
  intro x _ i hi X
  have no (Y) (m : Y ∈ S) : i ∉ rates A H x Y :=
    fun b => hi (mem_biUnion.mpr ⟨Y,m,b⟩)
  exact ⟨fun f Y m => (meet_insert (no Y m) X).mp (f Y m),
    fun f Y m => (meet_insert (no Y m) X).mpr (f Y m)⟩

theorem Regular.reads_small (reg : Regular A H t h p s ρ)
    (hp : 0 ≤ p) (v : valid t U S) (m : x ∈ fresh U) :
    p*((reads A H S x).card:ℝ) ≤ S.card := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hp)
  rw [Nat.cast_sum,mul_sum]
  apply (sum_le_sum fun i j => reg.mean _ (v.size m j)).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_one]

theorem Regular.reads_rare (reg : Regular A H t h p s ρ)
    (S : Finset (Finset (Fin n))) (hn : 2*U.card ≤ n)
    (c : 2*(h:ℝ) ≤ C) (i : α) (j : i ∈ A) :
    n*((hits (fresh U) (reads A H S) i).card:ℝ) ≤ C*(fresh U).card := by
  have sub : hits (fresh U) (reads A H S) i ⊆ H i := by
    intro x m
    obtain ⟨Y,_,b⟩ := mem_biUnion.mp (mem_filter.mp m).2
    exact (insert_subset_iff.mp (mem_filter.mp b).2).1
  have size : n ≤ 2*(fresh U).card := by
    rw [fresh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _))
  exact_mod_cast (Nat.mul_le_mul size ((card_le_card sub).trans (reg.bound i j))).trans_eq
    (show 2*(fresh U).card*h = 2*h*(fresh U).card by ring)

def Accurate (G : Family n t) (U : Finset (Fin n))
    (S : Finset (Finset (Fin n))) (s δ : ℝ) :=
  (s^S.card-δ)*(fresh U).card ≤ (extensions G U S).card ∧
  ((extensions G U S).card:ℝ) ≤ (s^S.card+2*δ)*(fresh U).card

theorem Regular.accurate (reg : Regular A H t h p s ρ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (sp : 0 ≤ s) (ss : s ≤ 1) (rp : 0 ≤ ρ) (v : valid t U S)
    (hn : 2*U.card < n) (pair : (S.card:ℝ)^2*ρ ≤ δ)
    (up : 0 < u) (cp : 0 ≤ C) (one : C*u ≤ 1) (budget : 2*C^2*u ≤ δ)
    (b : S.card ≤ C) (c : 2*(h:ℝ) ≤ C) :
    pr A p (fun X => ¬Accurate (sample t H X) U S s δ) ≤ 2*exp (-(u*δ/2*n)) := by
  have ne : (fresh U).Nonempty := by
    rw [← card_pos,fresh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have val (x) (m : x ∈ fresh U) (Y) (j : Y ∈ S) :
      pr A p (meet (rates A H x Y)) = s := reg.prob _ (v.size m j)
  apply le_trans _ (deviation (s := s^S.card) hp hp' up cp one budget ne (uses_reads A H U S)
    (fun _ m => (reg.reads_small hp v m).trans b) (reg.reads_rare S hn.le c)
    (fun x m => hit_low hp hp' sp (fun Y j => (val x m Y j).ge)) ?_)
  · apply pr_mono hp hp'
    intro X hx
    rw [v.count hx]
    exact id
  intro x m
  apply le_trans _ (add_le_add_right pair _)
  exact hit_high hp hp' sp ss rp (fun _ _ => filter_subset _ _)
    (fun Y j => (val x m Y j).le)
    (fun Y i Z j neq => reg.shared _ _ (v.size m i) (v.size m j) (v.distinct m i j neq))

end
end Designs.Pattern
