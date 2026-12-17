module

public import OrdinaryDesigns.Slices

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t v h J K : ℕ} {E : Family n t} {X : Family n k}
  {R S : Face n t → Family n k} {a : Schedule h}

/-- A row of any chosen block has a unique root. In particular,
a block at e cannot cover a different exceptional row. -/
structure Separated (E : Family n t) (R : Face n t → Family n k) : Prop where
  own : ∀ e ∈ E, ∀ T ∈ R e, e.val ⊆ T.val
  exclusive : ∀ e ∈ E, ∀ T ∈ R e, ∀ f ∈ E, f.val ⊆ T.val → e = f
  rows : ∀ e ∈ E, ∀ T ∈ R e, ∀ f ∈ E, ∀ U ∈ R f, ∀ r : Face n t,
    r.val ⊆ T.val → r.val ⊆ U.val → e = f

theorem Separated.mono (sep : Separated E R) (sub : ∀ e ∈ E, S e ⊆ R e) :
    Separated E S :=
  ⟨fun e he T ht => sep.own e he T (sub e he ht),
   fun e he T ht => sep.exclusive e he T (sub e he ht),
   fun e he T ht f hf U hu => sep.rows e he T (sub e he ht) f hf U (sub f hf hu)⟩

theorem Separated.degree_eq (sep : Separated E R) {e : Face n t} (he : e ∈ E) :
    degree (E.biUnion R) e.val = (R e).card := by
  apply congrArg Finset.card
  ext T
  constructor
  · intro ht
    obtain ⟨h,inc⟩ := mem_filter.mp ht
    obtain ⟨f,hf,hs⟩ := mem_biUnion.mp h
    exact (sep.exclusive f hf T hs e he inc) ▸ hs
  intro ht
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,ht⟩,sep.own e he T ht⟩

theorem Separated.load (sep : Separated E R) (size : ∀ e ∈ E, (R e).card ≤ v) :
    delta t (E.biUnion R) ≤ v := by
  apply Finset.sup_le
  intro r _
  by_cases pos : 0 < degree (E.biUnion R) r.val
  · obtain ⟨T,hT⟩ := card_pos.mp pos
    obtain ⟨ht,hr⟩ := mem_filter.mp hT
    obtain ⟨e,he,hs⟩ := mem_biUnion.mp ht
    refine le_trans (card_le_card ?_) (size e he)
    intro U hu
    obtain ⟨h,inc⟩ := mem_filter.mp hu
    obtain ⟨f,hf,hu⟩ := mem_biUnion.mp h
    exact (sep.rows f hf U hu e he T hs r inc hr) ▸ hu
  exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

/-- Part 4 of the sparse exceptional rows estimate, in the normalization
needed by the completion step. -/
def Thin (J K h : ℕ) (E : Family n t) (X : Family n k) : Prop :=
  ∀ S : Face n t → Family n k, (∀ e ∈ E, S e ⊆ X ∧ (S e).card ≤ h ∧
    ∀ T ∈ S e, e.val ⊆ T.val) → J * K * delta (t-1) (covered t (E.biUnion S)) ≤ n

theorem Thin.mono (ok : Thin J K h E X) {Y : Family n k} (sub : Y ⊆ X) :
    Thin J K h E Y := fun S hs => ok S fun e he => ⟨(hs e he).1.trans sub,(hs e he).2⟩

/-- Each root has its own nested supplies of blocks, available at the cuts.
The slices are computed using only the supplies up to the current stage. -/
def collect (a : Schedule h) (E : Family n t) (B : Face n t → Stage a → Family n k)
    (i : Stage a) := E.biUnion fun e => slices a (B e) i

variable {B : Face n t → Stage a → Family n k}

theorem collect_congr {B' : Face n t → Stage a → Family n k} {i : Stage a}
    (eq : ∀ e ∈ E, ∀ j ≤ i, B e j = B' e j) : collect a E B i = collect a E B' i :=
  biUnion_congr rfl fun e he => slices_congr _ (eq e he)

theorem collect_disjoint (sep : Separated E R) (sub : ∀ e ∈ E, ∀ i, B e i ⊆ R e) :
    Pairwise fun i j => Disjoint (collect a E B i) (collect a E B j) := by
  intro i j h
  apply disjoint_left.mpr
  intro T hi hj
  obtain ⟨e,he,h1⟩ := mem_biUnion.mp hi
  obtain ⟨f,hf,h2⟩ := mem_biUnion.mp hj
  have h3 := sub e he i (mem_sdiff.mp (slices_sub i h1)).1
  have h4 := sub f hf j (mem_sdiff.mp (slices_sub j h2)).1
  have eq := sep.exclusive e he T h3 f hf (sep.own f hf T h4)
  subst f
  exact disjoint_left.mp (slices_disjoint a (B e) h) h1 h2

theorem collect_properties (sep : Separated E R) (thin : Thin J K h E X)
    (sub : ∀ e ∈ E, ∀ i, B e i ⊆ R e) (inc : ∀ e ∈ E, R e ⊆ X)
    (enough : ∀ e ∈ E, ∀ i, level a i ≤ (B e i).card) (i : Stage a) :
    delta t (collect a E B i) ≤ step a i ∧
    J * K * delta (t-1) (covered t (collect a E B i)) ≤ n ∧
    (∀ e ∈ E, degree (collect a E B i) e.val = step a i) ∧
    (∀ T ∈ collect a E B i, ∃ e ∈ E, e.val ⊆ T.val) := by
  let U := fun e => slices a (B e) i
  have ss (e) (he : e ∈ E) : U e ⊆ R e :=
    (slices_sub i).trans (sdiff_subset.trans (sub e he i))
  have s := sep.mono ss
  refine ⟨s.load (fun e _ => slices_card i),thin U (fun e he => ⟨(ss e he).trans (inc e he),
    (slices_card i).trans (step_le _ i),s.own e he⟩),
    fun e he => (s.degree_eq he).trans (slices_full i (enough e he i)),?_⟩
  intro T hT
  obtain ⟨e,he,ht⟩ := mem_biUnion.mp hT
  exact ⟨e,he,s.own e he T ht⟩

end
end Designs.Draw
