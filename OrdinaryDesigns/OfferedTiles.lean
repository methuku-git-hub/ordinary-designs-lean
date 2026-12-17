module

public import OrdinaryDesigns.TrialFinish
public import OrdinaryDesigns.PlaceCap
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

open Words Residual Signed Real

variable {κ M D C H q a : ℕ} {F : Family n k} {G : Family n t}
  {U : Finset (Fin w)} {z : Tape n m w}

/-- The offers are a set of ordered placements, including private points. -/
def Offers (D q H a : ℕ) (U : Finset (Fin w)) (G : Family n t) (F : Family n k)
    (R : Finset (Family n t) → Family n t → Prop) (s : Finset (Fin w ↪ Fin n)) :=
  let f : ↥s → (Fin w ↪ Fin n) := Subtype.val
  (∀ i j, i ≠ j → Disjoint (placed f t i) (placed f t j)) ∧
    (∀ i B, place (f i) k B ∉ F) ∧
    ∃ W ⊆ G, D * delta (t-1) W ≤ n ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      SpreadSupply t q H (Rich (placedMask f k t U) W F σ a) ∧
      exp (-(σ^2 * Fintype.card ↥s)) <
        pr univ (1 / Fintype.card (Vertex k t U)) (Prunable
          (fun i => (tile t U).map (place (f i) t)) σ R)

/-- The set of offered positions may depend on the entire tape. -/
def Supplied (D q H a : ℕ) (U : Finset (Fin w)) (G : Family n t) (F : Family n k)
    (R : Finset (Family n t) → Family n t → Prop) (z : Tape n m w) :=
  ∃ (s : Finset (Fin w ↪ Fin n)) (pos : ↥s ↪ Fin m),
    (∀ i j, i.val j = z (pos i,j)) ∧ Offers D q H a U G F R s

def Offered (D C κ M q H a : ℕ) (U : Finset (Fin w))
    (G : Family n t) (F : Family n k) (z : Tape n m w) :=
  Supplied D q H a U G F (Ready D C κ M G F) z

theorem Supplied.mono {R S : Finset (Family n t) → Family n t → Prop}
    (s : Supplied D q H a U G F R z) (le : ∀ tiles A, R tiles A → S tiles A) :
    Supplied D q H a U G F S z := by
  obtain ⟨I,f,read,sep,clean,W,sub,small,σ,pos,bnd,spread,prob⟩ := s
  refine ⟨I,f,read,sep,clean,W,sub,small,σ,pos,bnd,spread,prob.trans_le ?_⟩
  have pc : 0 < (Fintype.card (Vertex k t U) : ℝ) := by
    have : Nonempty (Vertex k t U) := ⟨⟨∅,.same _⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply pr_mono (by positivity) ((div_le_one pc).mpr (by exact_mod_cast
    (show 1 ≤ Fintype.card (Vertex k t U) from Nat.cast_pos.mp pc)))
  intro Y _ ok V v loss
  obtain ⟨B,b,h⟩ := ok V v loss
  exact ⟨B,b,le _ _ h⟩

theorem process (ht : t ≤ k) (tp : 1 ≤ t) (hq : 1 ≤ q) (ha : 1 ≤ a) (hp : 1 ≤ H)
    (big : 2^(3*κ*(q*width H (M*2+1) (q*a))) < n)
    (size : k ≤ U.card) (adm : Admissible U.card k t 1) (all : AllStates k t U)
    (off : Offered D C κ M q H a U G F z) :
    Reliable t (3*κ) (M*2+1) (PaidBy t Can (FirstTwo D C κ M G F) z) := by
  obtain ⟨s,index,read,apart,clean,W,sub,thin,σ,pos,le,supply,mark⟩ := off
  obtain ⟨aux,role⟩ := roles (t := t) size
  let b := layout (F := F) all role apart (fun i e _ => clean i (aux e))
  have draw : Drawn z b := by
    refine ⟨index,?_⟩
    intro i e _ u hu
    change u ∈ (aux e).val.map i.val at hu
    obtain ⟨x,_,rfl⟩ := mem_map.mp hu
    exact ⟨x,(read i x).symm⟩
  have prob : exp (-(σ^2 * Fintype.card ↥s)) <
      pr univ (1 / Fintype.card (Vertex k t U)) (Prunable b.tile σ (Ready D C κ M G F)) := mark
  refine (first_sample ht tp hq ha hp big draw (graph_connected k t U)
    (vertices_many all adm (ht.trans size)) pos le supply prob).mono ?_
  rintro X ⟨Q,pay,test,ok⟩
  exact ⟨Q,pay,test,W,sub,thin,ok⟩

/-- A finite sufficient condition for the reserve. The last stage uses
the independent columns in Ready. -/
theorem construct (ht : t ≤ k) (tp : 1 ≤ t) (mp : 1 ≤ M)
    (hq : 1 ≤ q) (ha : 1 ≤ a) (hp : 1 ≤ H)
    (hn : 2^(3*κ) < n)
    (wide : 2^(3*(3*κ)*(q*width H (M*2*2+1) (q*a))) < n)
    (big : 2^(3*(3*κ)*(2*width 1 (M*2*2*2) 2)) < n)
    (small : 8*cost (3*(3*κ)) t (M*2*2)*m*w^k ≤ n^t)
    (size : k ≤ U.card) (adm : Admissible U.card k t 1) (all : AllStates k t U)
    (many : Fintype.card (Tape n m w) ≤
      2*(univ.filter (Offered (m := m) D C (3*κ) (M*2) q H a U G F)).card) :
    Reliable t κ M (Reserve.Data D C G F) := by
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_left κ (by decide : 0 < 3))).trans_lt hn
  apply combine ht mp h
  exact obtain_support ht tp (by omega) hn big small many (fun s => two_mono s)
    (fun _ hz => process ht tp hq ha hp wide size adm all (mem_filter.mp hz).2)

end
end Designs.Trials
