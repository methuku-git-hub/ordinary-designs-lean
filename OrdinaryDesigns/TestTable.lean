module

public import OrdinaryDesigns.TestProduct
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Testing
open Finset Real Filter Topology Fourier Signed Cut Pattern
open Draw (bit bit_pos bit_mono bit_no bit_yes bit_exists)
open scoped BigOperators Classical
noncomputable section

variable {α β ι : Type} {n k t b j d : ℕ}
  {G A : Family n t} {S H R X Y : Site n}
  {a δ M L c : ℝ} {e u : Face n t} {B : Face n k}

variable {μ : Law α} {Q P : α → Prop} {T : Finset ι}

variable [Fintype ι] {s : ι → Finset β}

def Law.table (s : ι → Finset β) (ne : ∀ i, (s i).Nonempty) : Law (ι → β) :=
  Law.uniform (Fintype.piFinset s) (Fintype.piFinset_nonempty.mpr ne)

theorem Law.mem_table (ne : ∀ i, (s i).Nonempty) (f : ι → β) :
    f ∈ (Law.table s ne).support ↔ ∀ i, f i ∈ s i :=
  Fintype.mem_piFinset

theorem Law.restrict (ne : ∀ i, (s i).Nonempty) (T : Finset ι) (H : Finset β)
    {z : ℝ} (rate : ∀ i ∈ T, (H.card:ℝ) / (s i).card ≤ z) :
    (Law.table s ne).prob (fun f => ∀ i ∈ T, f i ∈ H) ≤ z ^ T.card := by
  let v := fun i => if i ∈ T then (s i) ∩ H else s i
  have sub : (Fintype.piFinset s).filter (fun f => ∀ i ∈ T, f i ∈ H) ⊆
      Fintype.piFinset v := by
    intro f hf
    obtain ⟨m,h⟩ := mem_filter.mp hf
    exact Fintype.mem_piFinset.mpr fun i => by
      dsimp [v]
      split
      · exact mem_inter.mpr ⟨Fintype.mem_piFinset.mp m i,h i ‹_›⟩
      exact Fintype.mem_piFinset.mp m i
  unfold Law.table
  rw [Law.uniform_prob]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Nat.cast_nonneg _)).trans
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  have drop : ∀ i ∈ (univ : Finset ι), i ∉ T → ((v i).card:ℝ) / (s i).card = 1 := by
    intro i _ m
    dsimp [v]
    rw [ite_eq_right m,div_self (Nat.cast_pos.mpr (card_pos.mpr (ne i))).ne']
  rw [← prod_subset (subset_univ T) drop,← prod_const]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i m
  apply le_trans _ (rate i m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp [v]
  rw [ite_eq_left m]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem Law.single (ne : ∀ i, (s i).Nonempty) (i : ι) (x : β) :
    (Law.table s ne).prob (fun f => f i = x) ≤ 1 / (s i).card := by
  have h := Law.restrict ne {i} {x} (z := 1 / (s i).card) (by simp)
  simpa using h

end
end Designs.Testing
