module

public import OrdinaryDesigns.ListDetection
public import OrdinaryDesigns.Contact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Trimming
open Finset Fourier Real Filter Topology
open scoped Classical
noncomputable section

variable {n k t m h q L : ℕ} {K Q H : Family n k} {A W V P : Family n t}
  {e : Face n t} {tiles : Finset (Family n t)}
  {a p c d u D ρ : ℝ}

open Extension Balance
variable {F : Family n k} {C : ℕ}

def toll (k C : ℕ) := 2*C*2^k

theorem option_loss (P V A : Family n t) (F : Family n k)
    (s : P ⊆ A) (e : Face n t) :
    (options P F e).card ≤ (options (P ∩ V) F e).card +
      degree (touching k ((A \ V).erase e)) e.val := by
  let W := options P F e \ options (P ∩ V) F e
  have b : W.card ≤ degree (touching k ((A \ V).erase e)) e.val := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro T m
    obtain ⟨a,z⟩ := mem_sdiff.mp m
    obtain ⟨_,out,inc,live⟩ := mem_filter.mp a
    refine mem_filter.mpr ⟨?_,inc⟩
    by_contra bad
    apply z
    refine mem_filter.mpr ⟨mem_univ _,out,inc,?_⟩
    intro f j
    apply or_iff_not_imp_left.mpr
    intro ne
    have p := (live _ j).resolve_left ne
    exact mem_inter.mpr ⟨p,by_contra fun h => bad (mem_biUnion.mpr
      ⟨f,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨s p,h⟩⟩,mem_filter.mpr ⟨mem_univ _,j⟩⟩)⟩
  have z : (options P F e).card - (options (P ∩ V) F e).card ≤ W.card := le_card_sdiff _ _
  omega

theorem keep_many (ht : t < k) (s : P ⊆ A) (m : Many C P F e)
    (loss : toll k C*delta (t-1) (A \ V) ≤ n) : Many (2*C) (P ∩ V) F e := by
  let R := (A \ V).erase e
  have small : delta (t-1) R ≤ delta (t-1) (A \ V) :=
    Finset.sup_le fun u _ => (degree_mono (erase_subset _ _) u.val).trans (degree_le_delta _ _)
  have d : 2*C*degree (touching k R) e.val ≤ n^Designs.d k t := by
    apply (Nat.mul_le_mul_left _ (Repair.foreign k (show e ∉ R from notMem_erase _ _))).trans
    have a := full_degree_le (k := k-1) e (by omega)
    calc
      _ = degree (univ : Family n (k-1)) e.val * (toll k C*delta (t-1) R) := by
        unfold toll
        ring
      _ ≤ n^(k-1-t)*n := Nat.mul_le_mul a ((Nat.mul_le_mul_left _ small).trans loss)
      _ = _ := by rw [← pow_succ,show k-1-t+1 = Designs.d k t by unfold Designs.d; omega]
  have z := Nat.mul_le_mul_left (2*C) (option_loss P V A F s e)
  rw [Nat.mul_add] at z
  unfold Many at *
  unfold R at d
  rw [Nat.mul_assoc] at z
  omega

theorem toll_pos (k : ℕ) (cp : 1 ≤ C) : 0 < toll k C := by unfold toll; positivity

theorem legal_sub {Y : Family n k} (free : Disjoint K F)
    (sub : Y ⊆ K) (rows : covered t Y ⊆ V) : Y ⊆ legal V F :=
  fun T h => mem_filter.mpr ⟨mem_univ _,disjoint_left.mp free (sub h),
    fun _ m => rows (Thin.cover_mem.mpr ⟨T,h,m⟩)⟩

end
end Designs.Trimming
