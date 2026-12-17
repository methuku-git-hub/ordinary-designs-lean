module

public import OrdinaryDesigns.DenseCandidates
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

omit [NeZero M] in
theorem wt_add_le (f g : Word n t M) : wt (f+g) ≤ wt f + wt g :=
  (card_le_card supp_add).trans (card_union_le _ _)

omit [NeZero M] in
theorem wt_neg (f : Word n t M) : wt (-f) = wt f := by
  simp [wt,supp]

omit [NeZero M] in
theorem cut_add (f g : Word n t M) (V : Family n t) :
    cut (f+g) V = cut f V + cut g V := by
  funext e
  by_cases h : e ∈ V <;> simp [cut,h]

theorem tests_add_global (mem : g ∈ globalChecks M k tiles A) (inc : covered t K ⊆ A)
    (f : Word n t M) : detects K (f+g) = detects K f := by
  ext B
  simp only [detects,mem_filter]
  refine and_congr_right fun b => ?_
  rw [pair_add,(mem_filter.mp mem).2 _
    ((trace_sub (singleton_subset_iff.mpr b)).trans inc) (single_div B),add_zero]

theorem tests_global (mem : g ∈ globalChecks M k tiles A) (inc : covered t K ⊆ A) :
    detects K g = ∅ := by
  apply eq_empty_of_forall_notMem
  intro B m
  obtain ⟨b,v⟩ := mem_filter.mp m
  exact v ((mem_filter.mp mem).2 _ ((trace_sub (singleton_subset_iff.mpr b)).trans inc)
    (single_div B))

/-- If at most half the detection budget is lost at any remaining row,
each global check on the surviving tiles lifts with at most triple weight. -/
theorem lift_global {r : ℕ} (ret : Retains tiles kept A V)
    (inc : covered t K ⊆ A) (rows : covered t Q ⊆ V)
    (loss : ∀ e ∈ V, degree (K \ Q) e.val ≤ r) (gp : 0 < γ) (small : 2*(r:ℝ) ≤ γ)
    (det : Detect M tiles A K γ) (m : g ∈ globalChecks M k kept V) :
    ∃ u ∈ globalChecks M k tiles A, cut u V = g ∧ wt u ≤ 3*wt g := by
  induction a : wt g using Nat.strong_induction_on generalizing g with
  | h m₀ ih =>
    have ok := mem_code.mp (mem_filter.mp m).1
    by_cases z : wt g = 0
    · have eq : g = 0 := by
        funext e
        exact of_not_not fun ne => notMem_empty e (α := Face n t)
          ((card_eq_zero.mp z : supp g = ∅) ▸ (mem_supp.mpr ne : e ∈ supp g))
      exact ⟨0,global_zero,by ext; simp [eq,cut],by simp [wt,supp]⟩
    obtain ⟨f,rep,u,gu,eq⟩ := decompose (ret.extend (mem_filter.mp m).1)
    have test := det _ rep
    rw [← tests_add_global gu inc,eq] at test
    have lost := lost_tests (K := K) (Q := Q) (f := g) (L := r)
      (fun e b => loss e (by_contra fun h => mem_supp.mp b (ok.1 e h)))
    rw [tests_global m rows,card_empty,zero_add] at lost
    have shrink : 2*wt f ≤ wt g := by
      have h' : γ*(wt f:ℝ) ≤ wt g * (r:ℝ) :=
        test.trans (by exact_mod_cast lost)
      have h'' : γ*(2*(wt f:ℝ)) ≤ γ*wt g := by
        nlinarith only [h',mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (wt g) : (0:ℝ) ≤ _)]
      exact_mod_cast (mul_le_mul_iff_right₀ gp).mp h''
    have le : wt (cut f V) ≤ wt f := by
      rw [wt,cut_tile_support]
      exact card_le_card inter_subset_left
    have same : cut g V = g := by
      funext e
      by_cases h : e ∈ V <;> simp [cut,h,ok.1]
    have split : cut f V + cut u V = g := by rw [← cut_add,eq,same]
    have gm : cut f V ∈ globalChecks M k kept V := by
      have b := global_add m (global_neg (ret.restrict gu))
      rwa [← split,add_neg_cancel_right] at b
    obtain ⟨v,vh,ev,bv⟩ := ih _ (by omega : wt (cut f V) < m₀) gm rfl
    have bound := wt_add_le (-f) g
    rw [wt_neg,← eq,← add_assoc,neg_add_cancel,zero_add,eq] at bound
    refine ⟨v+u,global_add vh gu,by rw [cut_add,ev,split],?_⟩
    exact (wt_add_le v u).trans (by omega)

end
end Designs.Fourier
