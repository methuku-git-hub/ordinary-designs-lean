module

public import OrdinaryDesigns.Incidence
public import OrdinaryDesigns.Demands
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Signed
open Finset
open scoped Classical
noncomputable section

variable {n t k j r : ℕ} {X U : Finset (Fin n)}
  {v : Face n t → ℤ} {z : Face n k → ℤ} {x : Fin n}

def moment (v : Face n t → ℤ) (S : Finset (Fin n)) :=
  ∑ e : Face n t with S ⊆ e.val, v e

def shadow (t : ℕ) (z : Face n k → ℤ) (e : Face n t) := moment z e.val

def Integral (k : ℕ) (v : Face n t → ℤ) :=
  ∀ S : Finset (Fin n), S.card < t → (L k t S.card : ℤ) ∣ moment v S

/-- A relative support condition. No set with a nonzero coefficient may
contain j points of the distinguished set U. -/
def On (X U : Finset (Fin n)) (j : ℕ) (v : Face n t → ℤ) :=
  ∀ e, v e ≠ 0 → e.val ⊆ X ∧ (e.val ∩ U).card < j

theorem integral_of_nat {g : Face n t → ℕ} (h : Divisible k g) :
    Integral k (fun e => (g e : ℤ)) := by
  intro S hs
  obtain ⟨q,a⟩ := h _ hs (⟨S,rfl⟩ : Face n S.card)
  change (∑ e : Face n t with S ⊆ e.val, g e) = L k t S.card * q at a
  refine ⟨(q:ℤ),?_⟩
  simp only [moment,← Nat.cast_sum,a,Nat.cast_mul]

theorem shadow_add (v w : Face n k → ℤ) :
    shadow t (v + w) = shadow t v + shadow t w := by
  funext
  simp [shadow,moment,sum_add_distrib]

theorem moment_self (e : Face n t) (v : Face n t → ℤ) : moment v e.val = v e := by
  have eq : ((univ : Family n t).filter fun f => e.val ⊆ f.val) = {e} := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun s => Subtype.ext (eq_of_subset_of_card_le s
      (f.property.trans e.property.symm).le).symm,fun a => a ▸ Subset.refl _⟩
  rw [moment,eq,sum_singleton]

theorem shadow_moment (S : Finset (Fin n)) (le : S.card ≤ t) (z : Face n k → ℤ) :
    moment (shadow t z) S = (L k t S.card : ℤ) * moment z S := by
  change (∑ e : Face n t with S ⊆ e.val, ∑ B : Face n k with e.val ⊆ B.val, z B) = _
  simp only [sum_filter (s := (univ : Family n k))]
  unfold moment
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro B _
  by_cases h : S ⊆ B.val
  · rw [ite_eq_left h,← sum_filter,filter_filter,sum_const,nsmul_eq_mul,
      interval_card (⟨S,rfl⟩ : Face n S.card) _ le h,B.property]
    rfl
  rw [ite_eq_right h,mul_zero]
  exact sum_eq_zero fun e he => ite_eq_right fun a => h ((mem_filter.mp he).2.trans a)

theorem shadow_integral (t : ℕ) (z : Face n k → ℤ) : Integral k (shadow t z) := by
  intro S le
  rw [shadow_moment S le.le]
  exact dvd_mul_right _ _

theorem Integral.sub {w : Face n t → ℤ} (a : Integral k v) (b : Integral k w) :
    Integral k (v-w) := by
  intro S hs
  simp only [moment,Pi.sub_apply,sum_sub_distrib]
  exact dvd_sub (a S hs) (b S hs)

theorem On.shadow (h : On X U j z) (t : ℕ) : On X U j (Signed.shadow t z) := by
  intro e ne
  unfold Signed.shadow moment at ne
  obtain ⟨B,b,g⟩ := exists_ne_zero_of_sum_ne_zero ne
  have s := (mem_filter.mp b).2
  exact ⟨s.trans (h B g).1,(card_le_card (inter_subset_inter s (Subset.refl _))).trans_lt (h B g).2⟩

theorem On.combine {w : Face n t → ℤ} (a : On X U j v) (b : On X U j w)
    {f : Face n t → ℤ} (h : ∀ e, v e = 0 → w e = 0 → f e = 0) : On X U j f := by
  intro e ne
  by_cases u : v e = 0
  · exact b e (fun d => ne (h e u d))
  exact a e u

theorem On.add {w : Face n t → ℤ} (a : On X U j v) (b : On X U j w) :
    On X U j (v+w) := a.combine b (fun e s t => by simp [s,t])

theorem On.sub {w : Face n t → ℤ} (a : On X U j v) (b : On X U j w) :
    On X U j (v-w) := a.combine b (fun e s t => by simp [s,t])

theorem On.enlarge {Y : Finset (Fin n)} (a : On X U j v) (s : X ⊆ Y) : On Y U j v :=
  fun e h => ⟨(a e h).1.trans s,(a e h).2⟩

end
end Designs.Signed
