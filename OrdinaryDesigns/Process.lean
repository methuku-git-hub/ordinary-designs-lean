module

public import OrdinaryDesigns.Shared
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Designs
open Finset

variable {n k t v j h : ℕ}

theorem degree_mono {D G : Family n k} (sub : D ⊆ G) (U : Finset (Fin n)) :
    degree D U ≤ degree G U :=
  card_le_card (filter_subset_filter _ sub)

theorem degree_le_delta (D : Family n k) (e : Face n j) :
    degree D e.val ≤ delta j D :=
  le_sup (f := fun U : Face n j => degree D U.val) (mem_univ e)

@[simp] theorem delta_empty : delta j (∅ : Family n k) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold delta
  exact Finset.sup_le fun e _ => by simp [degree]

theorem orders_card (F : Family n k) :
    (orders F).card = (allowed F).card.factorial := by
  unfold orders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

theorem mem_orders {w : History n k} {F : Family n k} :
    w ∈ orders F ↔ w.Nodup ∧ w.toFinset = allowed F := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro p
    refine ⟨p.nodup_iff.mpr (nodup_toList _), ?_⟩
    ext x
    rw [List.mem_toFinset, p.mem_iff, mem_toList]
  · rintro ⟨nd, e⟩
    apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
    intro x
    rw [← List.mem_toFinset, e, mem_toList]

theorem H_mono (w : History n k) {i j : ℕ} (le : i ≤ j) :
    H w i ⊆ H w j := by
  intro x hx
  exact List.mem_toFinset.mpr ((List.take_sublist_take_left (l := w) le).subset
    (List.mem_toFinset.mp hx))

theorem finite_time_unique {p : Family n k → Prop} {w : History n k} {i j : ℕ}
    (hi : First w p i) (hj : First w p j) : i = j := by
  exact le_antisymm (le_of_not_gt fun h => hi.2.2 _ h hj.2.1)
    (le_of_not_gt fun h => hj.2.2 _ h hi.2.1)

theorem step_pos (a : Schedule h) (i : Stage a) : 1 ≤ step a i := a.property.2.1 i

theorem step_le (a : Schedule h) (i : Stage a) : step a i ≤ h :=
  Nat.le_of_lt_succ (a.val.2 i).isLt

theorem sum_step_le (a : Schedule h) : ∑ i, step a i ≤ h := a.property.2.2

/-- Assemble any nonempty schedule with total ≤ h. -/
theorem schedule_of_increments {s : ℕ} (hs : 1 ≤ s) (x : Fin s → ℕ)
    (hp : ∀ i, 1 ≤ x i) (ht : ∑ i, x i ≤ h) :
    ∃ a : Schedule h, ∃ e : Stage a ≃ Fin s, ∀ i, step a i = x (e i) := by
  have hs' : s ≤ h := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, x i := sum_le_sum fun i _ => hp i
    simpa using h1.trans ht
  have hex (i : Fin s) : x i < h + 1 :=
    Nat.lt_succ_of_le ((single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht)
  exact ⟨⟨⟨⟨s, Nat.lt_succ_of_le hs'⟩, fun i => ⟨x i, hex i⟩⟩, hs, hp, ht⟩,
    Equiv.refl _, fun _ => rfl⟩

/-- Union bound in the same integer normalization as Lemma 2. -/
theorem except_all {ι : Type} [Fintype ι] {u : ℕ} {F : Family n k}
    {p : ι → History n k → Prop}
    (hs : ∀ i, Except (u * (Fintype.card ι + 1)) F (p i)) :
    Except u F (fun w => ∀ i, p i w) := by
  classical
  choose Z sub bound good using hs
  refine ⟨univ.biUnion Z, biUnion_subset.mpr (fun i _ => sub i), ?_, ?_⟩
  · let c := Fintype.card ι + 1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c by exact Nat.succ_pos _)
    calc
      c * (u * (univ.biUnion Z).card) = (u * c) * (univ.biUnion Z).card := by
        rw [← Nat.mul_assoc, Nat.mul_comm c u]
      _ ≤ (u * c) * ∑ i, (Z i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, (u * c) * (Z i).card := mul_sum _ _ _
      _ ≤ ∑ _i : ι, (orders F).card := sum_le_sum fun i _ => bound i
      _ ≤ c * (orders F).card := by
        simp
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · exact fun w hw hz i => good i w hw (fun hwi => hz (mem_biUnion.mpr ⟨i, mem_univ _, hwi⟩))

theorem choose_grows (c l : ℕ) (hl : 0 < l) : c ≤ (c+l).choose l := by
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih =>
    rw [Nat.succ_add, Nat.choose_succ_left _ _ hl]
    have pos := Nat.choose_pos (show l - 1 ≤ c + l by omega)
    omega

end Designs
