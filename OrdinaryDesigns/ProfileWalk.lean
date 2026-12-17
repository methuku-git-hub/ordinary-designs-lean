module

public import OrdinaryDesigns.BlockWalk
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

open Residual

variable {m : ℕ} {M : Family n t} {c d : Face n t → ℕ} {p : Face n k → ℕ}

/-- Strip the prescribed rows one block at a time. The remaining incidences
are stored on private blocks. The final vector d pays for all of them. -/
theorem strip {p : Face n k → ℕ} {c : Face n t → ℕ} {M : Family n t}
    (ok : ∀ B, 0 < p B → (B.val ∩ U).card ≤ t)
    (budget : ∀ e, d e ≤ m) (le : ∀ e, c e ≤ d e)
    (inside : ∀ e ∈ M, d e = 0)
    (eq : ∀ e, tally p e + c e = d e + loadOf M e) :
    Walk k t m U M c ∅ d := by
  by_cases pos : ∃ B, 0 < p B
  case neg =>
    have z (e : Face n t) : tally p e = 0 := sum_eq_zero fun T _ =>
      Nat.eq_zero_of_not_pos (fun a => pos ⟨T,a⟩)
    have empty : M = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have a := eq e
      rw [z,loadOf,ite_eq_left he] at a
      have := le e
      omega
    subst M
    have same : c = d := by
      funext e
      simpa [z,loadOf] using eq e
    subst c
    exact .same _ _
  obtain ⟨B,b⟩ := pos
  let R := covered t {B}
  let p' := p - loadOf {B}
  let c' := c + loadOf (R \ M)
  have room (e) (h : e ∈ R \ M) : c e < d e := by
    obtain ⟨a,no⟩ := mem_sdiff.mp h
    have f := eq e
    rw [tally_split b,loadOf,ite_eq_left a,loadOf,ite_eq_right no] at f
    omega
  have step := remove_block k U (ok B b) (fun e he => (room e he).trans_le (budget e))
  have le' (e) : c' e ≤ d e := by
    change c e + loadOf (R \ M) e ≤ _
    rw [loadOf]
    split
    · exact room e (by assumption)
    simpa using le e
  have ok' (T) (h : 0 < p' T) := ok T (h.trans_le (Nat.sub_le _ _))
  have next := strip (M := M \ R) ok' budget le'
    (fun e he => inside e (mem_sdiff.mp he).1) (step_account eq b)
  exact step.thenStep next
termination_by ∑ B, p B
decreasing_by exact smaller p B b

theorem Profile.no_negative (a : Profile k U M) (e : Face n t) (sub : e.val ⊆ U) :
    tally a.minus e = 0 := by
  apply sum_eq_zero
  intro B h
  have s := subset_inter (mem_filter.mp h).2 sub
  exact Nat.eq_zero_of_not_pos fun p =>
    (a.negative B p).not_ge (e.property.ge.trans (card_le_card s))

theorem Profile.walk (a : Profile k U M) (sub : ∀ e ∈ M, e.val ⊆ U)
    (big : ∀ e : Face n t, tally a.minus e ≤ m) :
    Walk k t m U ∅ 0 M 0 := by
  have p : Walk k t m U M 0 ∅ (fun e => tally a.minus e) :=
    strip a.positive big (fun _ => Nat.zero_le _)
      (fun e h => a.no_negative _ (sub _ h)) (fun e => by simpa using a.eq e)
  have q : Walk k t m U ∅ 0 ∅ (fun e => tally a.minus e) :=
    strip (fun T h => (a.negative T h).le) big (fun _ => Nat.zero_le _) (by simp)
      (fun _ => by simp [loadOf])
  exact q.thenStep p.back

def states (k t : ℕ) (U : Finset (Fin n)) :=
  univ.filter fun M : Family n t => (∀ e ∈ M, e.val ⊆ U) ∧ Divisible k (loadOf M)

/-- One finite bound on the number of private blocks per row works
simultaneously for all the states of the tile. -/
theorem walks (hk : t ≤ k) (room : k+t ≤ ((univ : Finset (Fin n)) \ U).card) :
    ∃ m, ∀ M ∈ states k t U, Walk k t m U ∅ 0 M 0 := by
  have each (M : Family n t) :
      ∃ m : ℕ, ∀ m' ≥ m, M ∈ states k t U → Walk k t m' U ∅ 0 M 0 := by
    by_cases h : M ∈ states k t U
    · obtain ⟨_,sub,div⟩ := mem_filter.mp h
      obtain ⟨a⟩ := profiles hk room sub div
      exact ⟨univ.sup (fun e : Face n t => tally a.minus e),fun _ le _ =>
        a.walk sub fun e => (le_sup (f := fun e : Face n t => tally a.minus e)
          (mem_univ e)).trans le⟩
    exact ⟨0,fun _ _ a => False.elim (h a)⟩
  choose m spec using each
  exact ⟨univ.sup m,fun M h => spec M _ (le_sup (f := m) (mem_univ M)) h⟩

end
end Designs.Signed
