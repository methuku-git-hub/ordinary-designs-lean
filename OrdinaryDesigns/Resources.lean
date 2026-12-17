module

public import OrdinaryDesigns.Completion

@[expose] public section
namespace Designs.Residual
open Finset
open scoped Classical
noncomputable section

variable {n k t κ M G : ℕ}

/-- A supply of independent lists. The error parameter is an exponent. -/
def Reliable (t κ M : ℕ) (p : Family n k → Prop) : Prop :=
  ∀ m, n ≤ 2^(κ*m) →
    n^M * (univ.filter fun x : Lists n k t m => ¬ p (seen x)).card ≤
      Fintype.card (Lists n k t m)

theorem Reliable.mono {P Q : Family n k → Prop} (ok : Reliable t κ M P)
    (f : ∀ X, P X → Q X) : Reliable t κ M Q := by
  intro m size
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (ok m size)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hx).2 (f _ h)⟩

/-- The second task may depend on the result of the first. Its randomness
comes from disjoint columns. The two failure estimates are uniform. -/
theorem bind {P Q : Family n k → Prop} (big : 2^κ < n)
    (one : Reliable t (3*κ) (M*2) P)
    (two : ∀ X, P X → Reliable t (3*κ) (M*2) (fun Y => Q (X ∪ Y)))
    (mono : ∀ {X Y}, X ⊆ Y → Q X → Q Y) (hm : 1 ≤ M) :
    Reliable t κ M Q := by
  intro m size
  obtain ⟨r,s,rfl,sz,sz'⟩ := split_size big size
  have hn : 2 ≤ n := by have := Nat.two_pow_pos κ; omega
  have hn' : 2 ≤ n^M := hn.trans (Nat.le_self_pow (by omega) _)
  have err := one r sz
  rw [pow_mul] at err
  refine two_trials (appendLists n k t r s) hn' _ _ err ?_
  intro x hx
  have hp : P (seen x) := by simpa using hx
  have next := two _ hp s sz'
  rw [pow_mul] at next
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) next
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy ⊢
  exact fun h => hy (mono (seen_append x y) h)

/-- Realize the specified loads using distinct available blocks. -/
def Fill (g : Face n t → ℕ) (F X : Family n k) : Prop :=
  ∃ P : Family n k, Disjoint P F ∧ P ⊆ X ∧ ∀ e, degree P e.val = g e

theorem fill_mono {g : Face n t → ℕ} {F X Y : Family n k}
    (sub : X ⊆ Y) (ok : Fill g F X) : Fill g F Y := by
  obtain ⟨P,dj,inc,eq⟩ := ok
  exact ⟨P,dj,inc.trans sub,eq⟩

/-- Remove a family of blocks from a divisible vector, with no overservice. -/
def debit (g : Face n t → ℕ) (P : Family n k) (e : Face n t) := g e - degree P e.val

theorem debit_divisible {g : Face n t → ℕ} {P : Family n k}
    (div : Divisible k g) (le : ∀ e, degree P e.val ≤ g e) : Divisible k (debit g P) := by
  intro j hj U
  have eq : (∑ e : Face n t with U.val ⊆ e.val, debit g P e) +
      degree P U.val * L k t j = ∑ e : Face n t with U.val ⊆ e.val, g e := by
    rw [← flag_count P U hj.le, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => Nat.sub_add_cancel (le e)
  have h := div j hj U
  rw [← eq] at h
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left _ _)).mpr h

theorem fill_debit {g : Face n t → ℕ} {F X Y P : Family n k} (fresh : Disjoint P F)
    (use : P ⊆ X) (le : ∀ e, degree P e.val ≤ g e)
    (rest : Fill (debit g P) (F ∪ P) Y) : Fill g F (X ∪ Y) := by
  obtain ⟨R,h,sub,exactly⟩ := rest
  obtain ⟨hf,hp⟩ := disjoint_union_right.mp h
  refine ⟨P ∪ R,disjoint_union_left.mpr ⟨fresh,hf⟩,union_subset_union use sub,fun e => ?_⟩
  rw [degree_union hp.symm, exactly,debit,Nat.add_sub_of_le (le e)]

/-- Uniform estimate at one fixed maximum demand. -/
def SolvesAt (n k t v κ M C : ℕ) : Prop :=
  ∀ U : Family n t, C * delta (t-1) U ≤ n →
  ∀ g : Face n t → ℕ, (∀ e, g e ≤ v) → (∀ e, e ∉ U → g e = v) → Divisible k g →
  ∀ F : Family n k, C * delta t F ≤ B n k t → Reliable t κ M (Fill g F)

def Solves (k t v κ M : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, SolvesAt n k t v κ M C

/-- The one-copy decomposition estimate needed here. It only concerns
zero-one loads on a row family with few missing rows at each lower face. -/
def UnitRows : Prop :=
  ∀ k t κ M : ℕ, k > t → 1 ≤ t → 1 ≤ κ → 1 ≤ M → Solves k t 1 κ M

end
end Designs.Residual
