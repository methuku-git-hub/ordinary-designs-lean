module

public import OrdinaryDesigns.LiftChecks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Balance Reserve Residual
variable {A V W : Family n t} {K Q F : Family n k} {tiles kept : Finset (Family n t)}
  {f g u : Word n t M} {γ c D L α C₀ ξ : ℝ}

theorem Closed.subset (cl : Closed A α L C₀) (s : V ⊆ A) (lp : 0 < L) :
    Closed V α L C₀ := by
  intro W w
  obtain ⟨R,r,p,h⟩ := cl W (w.trans s)
  refine ⟨R,r,p,?_⟩
  have eq (i) : starRows V i = starRows A i ∩ V := by
    ext e
    simp only [starRows,mem_filter,mem_inter]
    exact ⟨fun a => ⟨⟨s a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  intro i hi
  rcases h i hi with sub|light
  · left
    intro e a
    rw [eq] at a
    obtain ⟨j,m,b⟩ := mem_biUnion.mp (sub (mem_inter.mp a).1)
    exact mem_biUnion.mpr ⟨j,m,by rw [eq]; exact mem_inter.mpr ⟨b,(mem_inter.mp a).2⟩⟩
  right
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity)) light
  exact inter_subset_inter (eq i ▸ inter_subset_left)
    (union_subset_union (Subset.refl _) (biUnion_mono fun j _ => by
      rw [eq]; exact inter_subset_left))

theorem sparse_lift (ret : Retains tiles kept A V)
    (lift : ∀ g ∈ globalChecks M k kept V, ∃ u ∈ globalChecks M k tiles A,
      cut u V = g ∧ wt u ≤ 3*wt g)
    (lp : 0 < L) (short : Sparse M k tiles A α L) : Sparse M k kept V α (3*L) := by
  intro g m
  obtain ⟨u,hu,eq,b⟩ := lift g m
  obtain ⟨R,r,z,add,cost,s⟩ := short _ hu
  refine ⟨R,r,fun i => cut (z i) V,?_,cost.trans ?_,?_⟩
  · rw [← eq,← add]
    funext e
    rw [Finset.sum_apply]
    by_cases h : e ∈ V <;> simp [cut,h,Finset.sum_apply]
  · rw [mul_comm 3,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) lp.le
  intro i hi
  refine ⟨ret.restrict (s i hi).1,?_⟩
  rw [cut_tile_support]
  intro e h
  obtain ⟨a,v⟩ := mem_inter.mp h
  exact mem_filter.mpr ⟨v,(mem_filter.mp ((s i hi).2 a)).2⟩

theorem stable_stars {r : ℕ} (ret : Retains tiles kept A V)
    (inc : covered t K ⊆ A) (rows : covered t Q ⊆ V)
    (loss : ∀ e ∈ V, degree (K \ Q) e.val ≤ r) (gp : 0 < γ) (small : 2*(r:ℝ) ≤ γ)
    (det : Detect M tiles A K γ) (lp : 0 < L)
    (short : Sparse M k tiles A α L) (cl : Closed A α (3*L) C₀) :
    Sparse M k kept V α (3*L) ∧ Closed V α (3*L) C₀ :=
  ⟨sparse_lift ret (fun _ => lift_global ret inc rows loss gp small det) lp short,
    cl.subset ret.sub (by positivity)⟩

end
end Designs.Fourier
