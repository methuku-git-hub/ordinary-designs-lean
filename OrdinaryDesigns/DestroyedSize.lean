module

public import OrdinaryDesigns.KilledTiles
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

theorem star_sites (inc : Y ⊆ X) (sep : DisjointCopies t Y) (tr : t ≤ R.card)
    (i : S.card ≤ t) : (sites Y (points R) S).card ≤ degree (sample t (points R) X) S := by
  let F := fun f : Fin m ↪ Fin n => starRows (tile t (points R f)) S
  have pair : (↑(sites Y (points R) S) : Set (Fin m ↪ Fin n)).PairwiseDisjoint F := by
    intro f j g l ne
    apply disjoint_left.mpr
    intro e a b
    exact ne (common_copy sep (mem_filter.mp j).1 (mem_filter.mp l).1
      (e := e) (R := R) (mem_filter.mp (mem_filter.mp a).1).2
      (mem_filter.mp (mem_filter.mp b).1).2)
  have ne (f) (j : f ∈ sites Y (points R) S) : (F f).Nonempty := by
    obtain ⟨Z,s,r,q⟩ := exists_subsuperset_card_eq (mem_filter.mp j).2 i
      (by rw [points,card_map]; exact tr)
    exact ⟨⟨Z,q⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,s⟩⟩
  apply (card_le_card_biUnion pair ne).trans
  apply card_le_card
  intro e h
  obtain ⟨f,j,a⟩ := mem_biUnion.mp h
  obtain ⟨l,b⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,f,inc (mem_filter.mp j).1,(mem_filter.mp l).2⟩,b⟩

theorem destroyed_size (Y : Finset (Fin m ↪ Fin n)) (t : ℕ) (R : Finset (Fin m))
    (S : Site n) :
    (destroyed t R Y S).card ≤ 2^m * (sites Y (points R) S).card := by
  rw [destroyed,← union_sample,Nat.mul_comm]
  apply card_biUnion_le.trans
  have b (f : Fin m ↪ Fin n) (_ : f ∈ sites Y (points R) S) :
      (atTile t R f).card ≤ 2^m := by
    rw [atTile,card_map,tile_size]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
      (by simpa using card_le_univ R))
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum b

theorem star_one (e : Face n t) (G : Family n t) :
    starRows G e.val ⊆ {e} := by
  intro u h
  exact mem_singleton.mpr (Subtype.ext (eq_of_subset_of_card_le
    (mem_filter.mp h).2 (by rw [u.property,e.property])).symm)

theorem below_card (Y : Family n t) (p : ∀ e, w e ≤ 1) :
    mass w Y ≤ Y.card := by
  rw [← mass_unit]
  exact sum_le_sum fun e _ => p e

theorem kill_low (l : S.card < t) (G : Family n t) (R : Finset (Fin m))
    (Y : Finset (Fin m ↪ Fin n)) :
    kill G R Y S = starRows G S ∪ destroyed t R Y S := by
  have q : layer t {S} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    exact l.ne ((congrArg card (mem_singleton.mp (mem_filter.mp h).2)).symm.trans e.property)
  rw [kill,q,union_empty]

theorem kill_high (inc : Y ⊆ X) (sep : DisjointCopies t Y) (tr : t ≤ R.card)
    (ap : 0 < a) (al : a ≤ 1) (big : 1+(2:ℝ)^m ≤ C) :
    Tops (kill (sample t (points R) X) R Y) (charged (sample t (points R) X) a) C := by
  let G := sample t (points R) X
  intro e
  have s : kill G R Y e.val ⊆ {e} ∪ destroyed t R Y e.val := by
    intro u h
    rcases mem_union.mp h with v|v
    · exact union_subset_union (star_one e G) (Subset.refl _) v
    exact mem_union_left _ (mem_singleton.mpr (Subtype.ext (mem_singleton.mp (mem_filter.mp v).2)))
  have pos := fun u => (weights G ap al u).1
  apply ((mono pos s).trans (union_mass pos _ _)).trans
  have p := (below_card (destroyed t R Y e.val) (fun u => (weights G ap al u).2)).trans
    (Nat.cast_le.mpr ((destroyed_size Y t R e.val).trans (Nat.mul_le_mul_left _
      (star_sites inc sep tr e.property.le))))
  have q : (degree G e.val:ℝ) ≤ charged G a e := by
    by_cases m : e ∈ G
    · rw [charged,ite_eq_left m]
      exact_mod_cast (card_le_card (star_one e G)).trans_eq (card_singleton _)
    have zero : starRows G e.val = ∅ := eq_empty_of_forall_notMem
      fun _ i => m ((mem_singleton.mp (star_one e G i)) ▸ (mem_filter.mp i).1)
    rw [← star_degree,zero,card_empty,Nat.cast_zero]
    exact pos _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at p
  have y := p.trans (mul_le_mul_of_nonneg_left q (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right big (pos e))
  rw [add_mul,one_mul]
  exact add_le_add (le_of_eq (sum_singleton _ _)) y

end
end Designs.Prune
