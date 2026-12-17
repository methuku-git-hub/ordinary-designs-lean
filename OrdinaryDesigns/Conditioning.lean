module

public import OrdinaryDesigns.Refill
public import OrdinaryDesigns.Counting
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs
open Finset
open scoped Classical
noncomputable section

variable {α β γ ι ψ : Type} [Fintype β]

/-- Uniformity survives forgetting part of the observations. -/
theorem UniformGiven.forget {Ω : Finset α} {D : α → γ} {X : α → β}
    (law : UniformGiven Ω D X) (S : α → ψ)
    (forget : ∀ z w, D z = D w → S z = S w) : UniformGiven Ω S X := by
  intro a _ T
  let A := fiber Ω S (S a)
  have split : (A.filter fun z => X z ∈ T).card =
      ∑ c ∈ A.image D, (fiber (A.filter fun z => X z ∈ T) D c).card :=
    card_eq_sum_card_fiberwise (f := D) (fun _ h => mem_image_of_mem _ (mem_filter.mp h).1)
  change Fintype.card β * (A.filter _).card = T.card * A.card
  rw [split,card_by_fibers A D,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c hc
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  obtain ⟨hΩ, hs⟩ := mem_filter.mp hz
  have restrict : fiber A D (D z) = fiber Ω D (D z) := by
    ext w
    simp only [fiber,A,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(forget w z h.2).trans hs⟩,h.2⟩⟩
  have commute : fiber (A.filter fun z => X z ∈ T) D (D z) =
      (fiber A D (D z)).filter fun z => X z ∈ T := by
    ext
    simp only [fiber,mem_filter,and_right_comm]
  rw [commute,restrict]
  exact law z hΩ T

/-- Swap an auxiliary value into the currently unobserved coordinate. -/
theorem coordinate_count [DecidableEq ι] [DecidableEq β] (i : ι) (U : Finset (ι → β))
    (invar : ∀ x ∈ U, ∀ b, Function.update x i b ∈ U) (T : Finset β) :
    Fintype.card β * (U.filter fun x => x i ∈ T).card = T.card * U.card := by
  rw [← card_univ, ← card_product, ← card_product]
  let swap := fun z : β × (ι → β) => (z.2 i, Function.update z.2 i z.1)
  have inv (z : β × (ι → β)) : swap (swap z) = z := by simp [swap]
  apply card_bij' (fun z _ => swap z) (fun z _ => swap z) _ _ (fun z _ => inv z) (fun z _ => inv z)
  · intro z hz
    obtain ⟨hu,ht⟩ := mem_filter.mp (mem_product.mp hz).2
    exact mem_product.mpr ⟨ht,invar _ hu _⟩
  · intro z hz
    obtain ⟨ht,hu⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨invar _ hu _, by simpa [swap] using ht⟩⟩

variable {n k t h m q : ℕ} {a : Schedule h}

def past (i : Stage a) (x : Batch n k t m a) :=
  fun j => if j < i then some (x j) else none

/-- Condition a joint uniform array on the earlier stages only. -/
theorem next_uniform {Ω : Finset α} {S : α → ψ} {X : α → Batch n k t m a}
    (law : UniformGiven Ω S X) (i : Stage a) :
    UniformGiven Ω (fun z => (S z,past i (X z))) (fun z => X z i) := by
  intro z hz T
  let U := (univ : Finset (Batch n k t m a)).filter fun x => past i x = past i (X z)
  let V := U.filter fun x => x i ∈ T
  let A := fiber Ω S (S z)
  have close (x : Batch n k t m a) (hx : x ∈ U) (b : Lists n k t m) :
      Function.update x i b ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply Eq.trans _ (mem_filter.mp hx).2
    funext j
    by_cases h : j < i
    · simp [past,h,Function.update_of_ne h.ne]
    · simp [past,h]
  have eq : Fintype.card (Lists n k t m) * V.card = T.card * U.card := by
    refine Eq.trans ?_ (coordinate_count i U close T)
    congr 2
    ext
    simp [V]
  have first := law z hz U
  have second := law z hz V
  let A' := fiber Ω (fun w => (S w,past i (X w))) (S z,past i (X z))
  have f : (A.filter fun w => X w ∈ U) = A' := by
    ext w
    simp [A,A',U,fiber,and_assoc]
  have g : (A.filter fun w => X w ∈ V) = A'.filter fun w => X w i ∈ T := by
    ext w
    simp [A,A',V,U,fiber,and_assoc]
  change Fintype.card (Batch n k t m a) * (A.filter fun w => X w ∈ U).card = U.card * A.card at first
  change Fintype.card (Batch n k t m a) * (A.filter fun w => X w ∈ V).card = V.card * A.card at second
  rw [f] at first
  rw [g] at second
  suffices Fintype.card (Lists n k t m) * (A'.filter fun w => X w i ∈ T).card = T.card * A'.card by
    refine Eq.trans ?_ this
    congr 2
    ext
    simp [A',fiber]
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨X z⟩)
  rw [Nat.mul_left_comm, second, ← Nat.mul_assoc, eq, Nat.mul_assoc, ← first, Nat.mul_left_comm]

/-- A concrete fibre certificate for the conditional law in Lemma 7.
Given the observations, every pair of a fresh batch and a restricted
batch occurs with the same multiplicity. Extra uninspected draws may
contribute multiplicity and need not be named. -/
def ReservedLaw (Ω : Finset α) (D : α → γ) (E : α → Family n t)
    (input : α → Batch n k t m a × Batch n k t m a) : Prop :=
  ∀ z ∈ Ω, ∃ c : ℕ, ∀ T : Finset (Batch n k t m a × Batch n k t m a),
    ((fiber Ω D (D z)).filter fun w => input w ∈ T).card =
      c * ((((univ : Finset (Batch n k t m a)) ×ˢ univ.filter (reserved (E z))).filter
        fun y => y ∈ T)).card

theorem uniform_replenish {Ω : Finset α} {D : α → γ} {E : α → Family n t}
    {input : α → Batch n k t m a × Batch n k t m a}
    (law : ReservedLaw Ω D E input) (fixed : ∀ z w, D z = D w → E z = E w) :
    UniformGiven Ω D (fun z => (replenish (E z) (input z)).1) := by
  intro z hz T
  obtain ⟨c,counts⟩ := law z hz
  let A := fiber Ω D (D z)
  let R := (univ : Finset (Batch n k t m a)).filter (reserved (E z))
  let : Fintype (Batch n k t m a) := inferInstance
  have full : A.card = c * (Fintype.card (Batch n k t m a) * R.card) := by
    simpa only [mem_univ,filter_true,card_product,card_univ,A,R] using counts univ
  have rest : (A.filter fun w => (replenish (E z) (input w)).1 ∈ T).card =
      c * (T.card * R.card) := by
    have count := counts (univ.filter fun y => (replenish (E z) y).1 ∈ T)
    simp only [mem_filter,mem_univ,true_and] at count
    rw [count]
    exact congrArg (c * ·) (replenish_count (E z) T)
  have eq : (A.filter fun w => (replenish (E w) (input w)).1 ∈ T) =
      A.filter fun w => (replenish (E z) (input w)).1 ∈ T := by
    apply filter_congr
    intro w hw
    rw [fixed w z (mem_filter.mp hw).2]
  change _ * (A.filter _).card = _ * A.card
  rw [eq,rest,full]
  ac_rfl

end
end Designs
