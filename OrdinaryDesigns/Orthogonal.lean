module

public import OrdinaryDesigns.LocalChecks
public import OrdinaryDesigns.Phase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Fourier
open Finset
open scoped Classical Real
noncomputable section

variable {n k t j M : ℕ} [NeZero M]

open Reserve Residual
variable {A V W : Family n t} {Q : Family n k}
  {tiles : Finset (Family n t)}

theorem shift (f : Word n t M) (hf : f ∈ code M k tiles A)
    (g : Word n t M → ℂ) :
    ∑ u ∈ code M k tiles A, g (u+f) = ∑ u ∈ code M k tiles A, g u := by
  have p := mem_code.mp hf
  apply sum_bij (fun u _ => u+f)
  · exact fun u h => mem_code.mpr ((mem_code.mp h).add p)
  · exact fun _ _ _ _ e => add_right_cancel e
  · intro v h
    exact ⟨v + -f,mem_code.mpr ((mem_code.mp h).add p.neg),neg_add_cancel_right _ _⟩
  exact fun _ _ => rfl

theorem orthogonal (b : Base k t M) (sub : V ⊆ A) :
    (∑ f ∈ code M k tiles A, phase (-pair f V)) =
      if Tilewise k tiles V then ((code M k tiles A).card : ℂ) else 0 := by
  split
  next h =>
    have e (f) (hf : f ∈ code M k tiles A) : phase (-pair f V) = 1 := by
      rw [(local_iff b sub).mp h _ hf,neg_zero,phase_zero]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one]
  next h =>
    obtain ⟨v,hv,ne⟩ := not_forall₂.mp ((local_iff b sub).not.mp h)
    let z := ∑ u ∈ code M k tiles A, phase (-pair u V)
    have eq : z * phase (-pair v V) = z := by
      unfold z
      rw [sum_mul]
      apply Eq.trans _ (shift v hv fun u => phase (-pair u V))
      exact sum_congr rfl fun u _ => by rw [pair_add,neg_add,phase_add]
    have a : phase (-pair v V) ≠ 1 := mt phase_one.mp (neg_ne_zero.mpr ne)
    exact (mul_eq_zero.mp (show z * (phase (-pair v V)-1) = 0 by
      rw [mul_sub,eq,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr a)

omit [NeZero M] in
theorem trace_sum (pack : IsPacking t Q) (f : Word n t M) :
    pair f (covered t Q) = ∑ B ∈ Q, pair f (covered t {B}) := by
  have eq : covered t Q = Q.biUnion fun B => covered t {B} := by
    ext e
    simp [Thin.cover_mem]
  unfold pair
  rw [eq]
  apply sum_biUnion
  intro B hb C hc ne
  refine disjoint_left.mpr ?_
  intro e eb ec
  have b : e.val ⊆ B.val := by simpa [Thin.cover_mem] using eb
  have c : e.val ⊆ C.val := by simpa [Thin.cover_mem] using ec
  exact ne (card_le_one.mp ((degree_le_delta Q e).trans pack)
    _ (mem_filter.mpr ⟨hb,b⟩) _ (mem_filter.mpr ⟨hc,c⟩))

omit [NeZero M] in
theorem pair_diff (f : Word n t M) (s : W ⊆ V) :
    pair f (V \ W) = pair f V - pair f W :=
  eq_sub_of_add_eq (sum_sdiff s)

theorem trace_sub {S : Family n k} (h : S ⊆ Q) :
    covered t S ⊆ covered t Q := by
  intro e he
  obtain ⟨T,a,b⟩ := Thin.cover_mem.mp he
  exact Thin.cover_mem.mpr ⟨T,h a,b⟩

theorem pack_sub {S : Family n k} (h : S ⊆ Q) (pack : IsPacking t Q) :
    IsPacking t S := by
  apply Finset.sup_le
  exact fun e _ => (degree_mono h _).trans ((degree_le_delta Q e).trans pack)

end
end Designs.Fourier
