module

public import OrdinaryDesigns.ByStrength
public import OrdinaryDesigns.Counting
public import OrdinaryDesigns.Stages

@[expose] public section
namespace Designs
open Finset
noncomputable section
open scoped Classical

variable {n k t h m u J K κ q : ℕ} {a : Schedule h}

abbrev Sample (q n k : ℕ) := Fin q × History n k

/-- The marks and inspected blocks determine all seeds. Before list i, the
earlier lists can be known. No future list occurs in this key. -/
def observation (S : Sample q n k → Stage a → Family n k)
    (x : Sample q n k → Stage a → Lists n k t m) (i : Stage a) (z : Sample q n k) :=
  (S z, fun j => if j < i then some (x z j) else none)

/-- A marked-draw construction to be supplied by Sections 3 and 4.1–4.2.
All hypotheses refer to seeds, list entries and ranks. No design or packing
family is supplied as part of this experiment. -/
def Experiment (t J K κ u : ℕ) (a : Schedule h) (F : Family n k) : Prop :=
  ∃ m : ℕ, n ≤ 2 ^ (κ * m) ∧ ∃ q : ℕ, 0 < q ∧
  ∃ S : Sample q n k → Stage a → Family n k,
  ∃ x : Sample q n k → Stage a → Lists n k t m,
  ∃ A ⊆ (univ : Finset (Fin q)) ×ˢ orders F,
    2 * u * (((univ : Finset (Fin q)) ×ˢ orders F) \ A).card ≤
      ((univ : Finset (Fin q)) ×ˢ orders F).card ∧
    (∀ i, UniformGiven A (observation S x i) (fun z => x z i)) ∧
    (∀ z ∈ A, ∃ E r, Prepared t J K a F (S z) E z.2 r ∧
      (∀ i, Usable F E (x z i) (H z.2 (r i))) ∧
      Replay a m t z.2 r (fun w => S (z.1,w)) (fun w => x (z.1,w)))

def MarkedDraws : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ κ : ℕ, 1 ≤ κ ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀,
      ∀ K u : ℕ, 1 ≤ K → 1 ≤ u → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t → Experiment t J K κ u a F

variable (F : Family n k) (P : Stage a → Set (Family n k))
    (S : Sample q n k → Stage a → Family n k)
    (x : Sample q n k → Stage a → Lists n k t m)

/-- Earlier selectors give the same forbidden family throughout an observation fibre. -/
theorem observed_ban (i : Stage a) {z z' : Sample q n k}
    (eq : observation S x i z = observation S x i z') :
    ban F (run F P (S z) (x z)) i = ban F (run F P (S z') (x z')) i := by
  obtain ⟨hs, hx⟩ := Prod.mk.inj eq
  apply ban_congr
  intro j hj
  apply run_congr
  · exact fun _ _ => congrFun hs _
  · intro l hl
    have hli := hl.trans_lt hj
    simpa only [hli, ite_true, Option.some.injEq] using congrFun hx l

theorem stage_failure {A : Finset (Sample q n k)} (i : Stage a)
    (law : UniformGiven A (observation S x i) (fun z => x z i))
    (lists : ListEstimate n k t h κ J K) (size : n ≤ 2 ^ (κ*m))
    (valid : Valid n k t a) (pack : ∀ j, PackingHyp t J K (P j)) :
    n * (A.filter fun z => BadStep F P (S z) (x z) J K i).card ≤ A.card := by
  apply conditional_count law
  intro z _
  let R := ban F (run F P (S z) (x z)) i
  by_cases seed : SeedBounds t (step a i) J K (S z i) R
  · refine ⟨failures t m (step a i) (P i) (S z i) R,
      lists _ (step_pos a i) (step_le a i) (valid i) (P i) (pack i) _ _ seed m size, ?_⟩
    intro z' _ eq
    have hs : S z' = S z := (Prod.mk.inj eq).1
    unfold BadStep
    rw [observed_ban F P S x i eq, hs]
    exact and_iff_right seed
  · refine ⟨∅, by simp, ?_⟩
    intro z' _ eq
    have hs : S z' = S z := (Prod.mk.inj eq).1
    unfold BadStep
    rw [observed_ban F P S x i eq, hs]
    exact iff_of_false (fun h => seed h.1) (notMem_empty _)

theorem finite_prescribing (experiment : Experiment t J K κ u a F)
    (lists : ListEstimate n k t h κ J K) (size : J*K*h ≤ B n k t)
    (large : 2*u*h ≤ n) (hf : J*K*delta t F ≤ B n k t)
    (valid : Valid n k t a) (pack : ∀ j, PackingHyp t J K (P j)) :
    ∃ Φ : Rules n k a, Except u F (Success t a (fun i => ContainsPacking (P i)) Φ) := by
  obtain ⟨m, hm, q, hq, seeds, arrays, A, sub, checks, laws, passed⟩ := experiment
  let bad := fun i => A.filter fun z => BadStep F P (seeds z) (arrays z) J K i
  have each : ∀ i, n * (bad i).card ≤ A.card :=
    fun i => stage_failure F P seeds arrays i (laws i) lists hm valid pack
  have len : Fintype.card (Stage a) ≤ h := by
    unfold Stage
    rw [Fintype.card_fin]
    exact Nat.le_of_lt_succ a.val.1.isLt
  have bound := error_budget sub checks ((Nat.mul_le_mul_left _ len).trans large) bad each
  let Φ := fun l : Fin q => rules F P (fun w => seeds (l,w)) (fun w => arrays (l,w))
  have ne : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,hq⟩, mem_univ _⟩
  suffices ∃ l ∈ (univ : Finset (Fin q)),
      Except u F (Success t a (fun i => ContainsPacking (P i)) (Φ l)) by
    obtain ⟨l, _, done⟩ := this
    exact ⟨Φ l, done⟩
  apply fix_tape ne _ bound
  intro l hl w hw hz
  have ha : (l,w) ∈ A := by
    by_contra missing
    exact hz (mem_union_left _ (mem_sdiff.mpr ⟨mem_product.mpr ⟨hl, hw⟩, missing⟩))
  obtain ⟨E, r, prep, use, replay⟩ := passed (l,w) ha
  refine success_of_replay prep use replay hf size ?_
  intro i fail
  exact hz (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨ha, fail⟩⟩))

def IndependentListsAt (k t : ℕ) : Prop :=
  ∀ h κ : ℕ, k > t → t ≥ 1 → h ≥ 1 → κ ≥ 1 →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ K : ℕ, 1 ≤ K →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ListEstimate n k t h κ J K

/-- Paper I, Lemma 2 reduced to the independent-list theorem and a marked
experiment. This theorem chooses all constants in the order of the manuscript. -/
theorem prescribing_at_of_lists (lists : IndependentListsAt k t) (draws : MarkedDraws) :
    PrescribingAt k t := by
  intro h hkt ht hh
  obtain ⟨κ, hk, J₁, dr⟩ := draws k t h hkt ht hh
  obtain ⟨J₂, li⟩ := lists h κ hkt ht hh hk
  let J := max 2 (max J₁ J₂)
  refine ⟨J, le_max_left _ _, ?_⟩
  intro K u hK hu
  obtain ⟨n₁, hd⟩ := dr J (by unfold J; omega) K u hK hu
  obtain ⟨n₂, hl⟩ := li J (by unfold J; omega) K hK
  refine ⟨n₁ + n₂ + k + J*K*h + 2*u*h, by omega, ?_⟩
  intro n hn a va F hf P pack
  have size : J*K*h ≤ B n k t := by
    unfold B d
    exact (choose_grows (J*K*h) (k-t) (by omega)).trans (Nat.choose_le_choose _ (by omega))
  exact finite_prescribing F P (hd n (by omega) a va F hf) (hl n (by omega))
    size (by omega) hf va pack

theorem prescribing_of_lists_and_draws (lists : IndependentLists) (draws : MarkedDraws) :
    Prescribing := fun k t => prescribing_at_of_lists (lists k t) draws

end
end Designs
