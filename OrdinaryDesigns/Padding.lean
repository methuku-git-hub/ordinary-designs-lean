module

public import OrdinaryDesigns.Requests
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Preimage

@[expose] public section
namespace Designs.Pad
open Finset
open scoped Classical
noncomputable section

variable {n z k t j : ℕ}

/-- A bounded interval above every order contains an admissible order
at index one. Take z congruent to t-1 modulo every (t-j)L_j. -/
theorem nearby (hk : t ≤ k) (ht : 1 ≤ t) :
    ∃ c : ℕ, ∀ n ≥ k, ∃ z, n ≤ z ∧ z ≤ n+c ∧ Admissible z k t 1 := by
  let a := fun j => L k t j * (t-j)
  let m := ∏ j ∈ range t, a j
  have pos : 0 < m := by
    apply prod_pos
    intro j hj
    exact Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right hk _))
      (Nat.sub_pos_of_lt (mem_range.mp hj))
  refine ⟨m+t,?_⟩
  intro n hn
  let z := m*(n/m+1) + (t-1)
  have lower := Nat.lt_mul_div_succ n pos
  have upper := Nat.mul_div_le n m
  have nz : n ≤ z := by unfold z; omega
  refine ⟨z,nz,by unfold z; rw [Nat.mul_add,mul_one]; omega,?_⟩
  intro j hj
  have div : L k t j * (t-j) ∣ z-j-(t-j-1) := by
    have eq : z-j-(t-j-1) = m*(n/m+1) := by unfold z; omega
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem a (mem_range.mpr hj)) _
  rw [one_mul]
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hj)
  have eq := Nat.choose_succ_right_eq (z-j) (t-j-1)
  rw [show t-j-1+1 = t-j by omega] at eq
  rw [eq]
  exact dvd_mul_of_dvd_right div _

def up (h : n ≤ z) (j : ℕ) : Face n j ↪ Face z j where
  toFun U := ⟨U.val.map (Fin.castLEEmb h),by rw [card_map,U.property]⟩
  inj' := fun _ _ eq => Subtype.ext (map_inj.mp (congrArg Subtype.val eq))

theorem up_val (h : n ≤ z) (U : Face n j) :
    (up h j U).val = U.val.map (Fin.castLEEmb h) := rfl

theorem up_subset (h : n ≤ z) {U : Face n j} {T : Face n k} :
    (up h j U).val ⊆ (up h k T).val ↔ U.val ⊆ T.val := map_subset_map

def old (h : n ≤ z) := (univ : Finset (Fin n)).map (Fin.castLEEmb h)

theorem old_face (h : n ≤ z) {U : Face z j} :
    U.val ⊆ old h ↔ ∃ S, up h j S = U := by
  constructor
  · intro sub
    obtain ⟨S,_,eq⟩ := subset_map_iff.mp sub
    have size := U.property
    rw [eq,card_map] at size
    exact ⟨⟨S,size⟩,Subtype.ext eq.symm⟩
  rintro ⟨S,rfl⟩
  exact map_subset_map.mpr (subset_univ _)

theorem up_old (h : n ≤ z) (U : Face n j) : (up h j U).val ⊆ old h :=
  (old_face h).mpr ⟨U,rfl⟩

theorem degree_up (h : n ≤ z) (D : Family n k) (U : Face n j) :
    degree (D.map (up h k)) (up h j U).val = degree D U.val := by
  unfold degree
  rw [filter_map,card_map]
  congr 1
  exact filter_congr fun _ _ => up_subset h

theorem delta_up (h : n ≤ z) (D : Family n k) (j : ℕ) :
    delta j (D.map (up h k)) ≤ delta j D := by
  apply Finset.sup_le
  intro U _
  by_cases sub : U.val ⊆ old h
  · obtain ⟨S,rfl⟩ := (old_face h).mp sub
    rw [degree_up]
    exact degree_le_delta D S
  have eq : degree (D.map (up h k)) U.val = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨hT,s⟩ := mem_filter.mp ht
    obtain ⟨V,_,rfl⟩ := mem_map.mp hT
    exact sub (s.trans (up_old h V))
  rw [eq]
  exact Nat.zero_le _

/-- Keep precisely those blocks wholly on the old points. -/
def restrict (h : n ≤ z) (D : Family z k) : Family n k :=
  univ.filter fun T => up h k T ∈ D

def lostBlocks (h : n ≤ z) (D : Family z k) :=
  D.filter fun T => ¬ T.val ⊆ old h

theorem lost_degree (h : n ≤ z) (ht : 1 ≤ t) {D : Family z k}
    (pack : IsPacking t D) (S : Face n (t-1)) :
    degree (lostBlocks h D) (up h _ S).val ≤ z-n := by
  let U := up h _ S
  let Z := univ \ old h
  have cnt : Z.card = z-n := by
    rw [show Z = univ \ old h from rfl,card_sdiff_of_subset (subset_univ _),old,card_map,
      card_fin,card_fin]
  let H := fun x => D.filter fun T => insert x U.val ⊆ T.val
  have each (x : Fin z) (hx : x ∈ Z) : (H x).card ≤ 1 := by
    have ne : x ∉ U.val := fun hh => (mem_sdiff.mp hx).2 (up_old h S hh)
    let e : Face z t := ⟨insert x U.val,by rw [card_insert_of_notMem ne,U.property]; omega⟩
    exact (degree_le_delta D e).trans pack
  have sub : ((lostBlocks h D).filter fun T => U.val ⊆ T.val) ⊆ Z.biUnion H := by
    intro T hT
    obtain ⟨a,b⟩ := mem_filter.mp hT
    obtain ⟨c,d⟩ := mem_filter.mp a
    obtain ⟨x,hx,hz⟩ := not_subset.mp d
    exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,hz⟩,mem_filter.mpr
      ⟨c,insert_subset hx b⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ((sum_le_sum each).trans_eq ?_)
  simp [cnt]

end
end Designs.Pad
