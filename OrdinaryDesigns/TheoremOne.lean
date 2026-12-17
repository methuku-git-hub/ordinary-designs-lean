module

public import OrdinaryDesigns.ByStrength
public import OrdinaryDesigns.Process
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Designs
open Finset

variable {n k t h v u J K : ℕ}

theorem empty_list_bound : ListBound t J (fun _ : Fin 1 => (∅ : Family n k)) := by
  intro T
  by_cases he : T = ∅
  · subst T
    simp
  · simp [he]

theorem empty_packing_hyp : PackingHyp t J K ({∅} : Set (Family n k)) := by
  refine ⟨?_, fun _ => rfl, fun _ C _ => ⟨1, le_rfl, fun _ => ∅, ?_, empty_list_bound⟩⟩
  · rintro P (rfl : P = ∅)
    simp [IsPacking]
  · exact fun _ => ⟨rfl, disjoint_empty_left _⟩

theorem necessary {G : Family n k} (p : HasDesign t v G) : MinDegree t v G := by
  obtain ⟨D, sub, _, deg⟩ := p
  exact fun e => (deg e).symm.le.trans (degree_mono sub e.val)

theorem first_design {w : History n k} {j : ℕ} (τ : Tau t v w j)
    (p : HasDesign t v (H w j)) : SigmaTime t v w j :=
  ⟨τ.1, p, fun r hr q => τ.2.2 r hr (necessary q)⟩

theorem forget_packing {w : History n k} {a : Schedule h} {Φ : Rules n k a}
    {p : Stage a → Family n k → Prop} (s : Success t a p Φ w) :
    Success t a (fun _ _ => True) Φ w := by
  obtain ⟨j, τ, ok, disj⟩ := s
  exact ⟨j, τ, fun i => ⟨(ok i).1, (ok i).2.1, trivial⟩, disj⟩

/-- A single successful schedule suffices for each index. -/
theorem hits_of_schedules {w : History n k} {Φ : (a : Schedule h) → Rules n k a}
    (success : ∀ a, Valid n k t a → Success t a (fun _ _ => True) (Φ a) w) :
    Hits t h w := by
  intro v hv hvh adm
  let a : Schedule h :=
    ⟨⟨⟨1, Nat.lt_succ_of_le (hv.trans hvh)⟩, fun _ => ⟨v, Nat.lt_succ_of_le hvh⟩⟩,
      le_rfl, fun _ => hv, by change (∑ _ : Fin 1, v) ≤ h; simpa using hvh⟩
  let i : Stage a := ⟨0, Nat.zero_lt_one⟩
  have eq : level a i = v := by
    have hs : ∀ j : Stage a, j ≤ i := fun j => Nat.le_of_lt_succ j.isLt
    simp only [level, hs, ite_true]
    change (∑ _ : Fin 1, v) = v
    simp
  obtain ⟨j, ht, ok, -⟩ := success a (fun _ => adm)
  have τ := ht i
  rw [eq] at τ
  exact ⟨j i, first_design τ ⟨_, (ok i).2.1, (ok i).1⟩, τ⟩

/-- A fixed collection of rules works for all schedules on a common event. -/
theorem simultaneous {F : Family n k}
    (hs : ∀ a : Schedule h, Valid n k t a →
      ∃ Φ : Rules n k a, Except (u * (Fintype.card (Schedule h) + 1)) F
        (Success t a (fun _ _ => True) Φ)) :
    ∃ Φ : (a : Schedule h) → Rules n k a, Except u F fun w =>
      Hits t h w ∧ ∀ a, Valid n k t a → Success t a (fun _ _ => True) (Φ a) w := by
  classical
  have aux (a : Schedule h) :
      ∃ Φ : Rules n k a, Except (u * (Fintype.card (Schedule h) + 1)) F
        (fun w => Valid n k t a → Success t a (fun _ _ => True) Φ w) := by
    by_cases va : Valid n k t a
    · obtain ⟨Φ, Z, sub, bnd, ok⟩ := hs a va
      exact ⟨Φ, Z, sub, bnd, fun w hw hz _ => ok w hw hz⟩
    · exact ⟨fun _ _ => ∅, ∅, empty_subset _, by simp, fun _ _ _ p => (va p).elim⟩
  choose Φ hΦ using aux
  obtain ⟨Z, sub, bnd, ok⟩ := except_all hΦ
  exact ⟨Φ, Z, sub, bnd, fun w hw hz => ⟨hits_of_schedules (ok w hw hz), ok w hw hz⟩⟩

/-- Minimize the number of failures across all simultaneous strategies.
This works even though a strategy has arbitrary values off the legal prefixes. -/
theorem best_rule {α : Type} (a : α) (F : Family n k) (ok : α → History n k → Prop) :
    ∃ φ : α, ∀ u, (∃ ψ, Except u F (ok ψ)) → Except u F (ok φ) := by
  classical
  let P := fun m : ℕ => ∃ ψ, ∃ Z ⊆ orders F, Z.card = m ∧
    ∀ w ∈ orders F, w ∉ Z → ok ψ w
  have h : ∃ m, P m :=
    ⟨_, a, orders F, Subset.refl _, rfl, fun _ hw hz => (hz hw).elim⟩
  obtain ⟨φ,Z,sub,eq,good⟩ := Nat.find_spec h
  refine ⟨φ,?_⟩
  rintro u ⟨ψ,Y,sub',bnd,works⟩
  have le : Z.card ≤ Y.card := eq.le.trans (Nat.find_min' h ⟨ψ,Y,sub',rfl,works⟩)
  exact ⟨Z,sub,(Nat.mul_le_mul_left u le).trans bnd,good⟩

/-- Paper I, Theorem 1 from the full Lemma 2. -/
theorem ordinary_at (lemmaTwo : PrescribingAt k t) : OrdinaryAt k t := by
  intro h hkt ht hh
  obtain ⟨J, hj, prescribe⟩ := lemmaTwo h hkt ht hh
  have jp : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have best (n : ℕ) (F : Family n k) := best_rule
    (α := (a : Schedule h) → Rules n k a) (fun _ _ _ => ∅) F
    (fun φ w => Hits t h w ∧ ∀ a, Valid n k t a → Success t a (fun _ _ => True) (φ a) w)
  choose Φ optimal using best
  refine ⟨min (J : ℝ)⁻¹ (1/4), lt_min (inv_pos.mpr jp)
    (div_pos zero_lt_one (Nat.ofNat_pos)), Φ, ?_⟩
  intro u hu
  obtain ⟨n₀, hn₀, bound⟩ := prescribe 1 (u * (Fintype.card (Schedule h) + 1))
    le_rfl (Nat.mul_pos hu (Nat.succ_pos _))
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn F hf
  have hf' : J * 1 * delta t F ≤ B n k t := by
    have hle := hf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg _))
    rw [Nat.mul_one, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
    exact (le_inv_mul_iff₀ jp).mp hle
  apply optimal n F u
  apply simultaneous
  intro a va
  obtain ⟨Φ, Z, sub, bnd, ok⟩ := bound n hn a va F hf' (fun _ => {∅})
    (fun _ => empty_packing_hyp)
  exact ⟨Φ, Z, sub, bnd, fun w hw hz => forget_packing (ok w hw hz)⟩

theorem ordinary_of_prescribing (lemmaTwo : Prescribing) : Ordinary :=
  fun k t => ordinary_at (lemmaTwo k t)

end Designs
