module

public import OrdinaryDesigns.RelativeStep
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

theorem base_support (size : X.card = k+t) (big : k+t ≤ (X \ U).card)
    (pos : 1 ≤ j) (v : Face n t → ℤ) : On X U j (inverse (k := k) X v) := by
  have eq : X \ U = X := eq_of_subset_of_card_le sdiff_subset (size.le.trans big)
  have dj : Disjoint X U := by
    apply disjoint_left.mpr
    intro x h
    exact (mem_sdiff.mp (show x ∈ X \ U by rwa [eq])).2
  intro B ne
  have sub : B.val ⊆ X := by
    by_contra h
    exact ne (sum_eq_zero (fun S _ => ite_eq_right fun a => h (a.trans sdiff_subset)))
  exact ⟨sub,by rw [disjoint_iff_inter_eq_empty.mp (dj.mono_left sub),card_empty]; exact pos⟩

/-- Relative integral decomposition, allowing an arbitrary upper bound on
the number of points from U. The proof removes one point at a time until
the inclusion matrix is square. -/
theorem decompose (hk : t ≤ k) (size : k+t ≤ (X \ U).card) (a : On X U j v)
    (div : Integral k v) : ∃ z : Face n k → ℤ, On X U j z ∧ shadow t z = v := by
  induction X using Finset.strongInductionOn generalizing t k j with
  | _ X ih =>
    by_cases pos : 1 ≤ j
    case neg =>
      refine ⟨0,fun e h => False.elim (h rfl),?_⟩
      funext e
      have zero : v e = 0 := by_contra fun b => pos (Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (a e b).2))
      simp [shadow,moment,zero]
    have room := size.trans (card_le_card (sdiff_subset : X \ U ⊆ X))
    by_cases eq : X.card = k+t
    · exact ⟨inverse X v,base_support eq size pos v,base hk eq a div⟩
    cases t with
    | zero => exact zero_case a size
    | succ t =>
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨x,hx,sm⟩ := removable size (by omega)
        have lt := erase_ssubset hx
        obtain ⟨z,hz,ez⟩ := ih _ lt (show t ≤ k by omega) (by omega)
          (a.link x) (link_integral div)
        obtain ⟨w,hw,ew⟩ := ih _ lt hk sm (eliminate hx a hz ez)
          (div.sub (shadow_integral _ _))
        refine ⟨lift x z + w,(hz.lift hx).add (hw.enlarge (erase_subset _ _)),?_⟩
        rw [shadow_add,ew,add_sub_cancel]

/-- Signed decomposition for a complete host, including t = 0 and k = t. -/
theorem complete (hk : t ≤ k) (size : k+t ≤ n) (div : Integral k v) :
    ∃ z : Face n k → ℤ, shadow t z = v := by
  have a : On univ ∅ 1 v := fun _ _ => ⟨subset_univ _,by simp⟩
  obtain ⟨z,_,eq⟩ := decompose hk (by simpa) a div
  exact ⟨z,eq⟩

/-- For the graph construction, a zero restriction to the tile means all
correction blocks can be chosen to use fewer than t of its points. -/
theorem external (hk : t ≤ k) (size : k+t ≤ (X \ U).card) (div : Integral k v)
    (inside : ∀ e, v e ≠ 0 → e.val ⊆ X) (zero : ∀ e, e.val ⊆ U → v e = 0) :
    ∃ z : Face n k → ℤ, On X U t z ∧ shadow t z = v := by
  apply decompose hk size _ div
  intro e ne
  refine ⟨inside e ne,lt_of_not_ge ?_⟩
  intro big
  have eq := eq_of_subset_of_card_le (inter_subset_left : e.val ∩ U ⊆ e.val)
    (e.property.le.trans big)
  exact ne (zero e (eq.symm.subset.trans inter_subset_right))

end
end Designs.Signed
