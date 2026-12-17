module

public import OrdinaryDesigns.DenseSupply

@[expose] public section
namespace Designs.Link
open Finset Balance Residual Reserve
open scoped Classical
noncomputable section

variable {n k t D κ p : ℕ}

theorem full (size : D*t ≤ n) : Dense D (univ : Family n t) := by
  let X := (univ : Finset (Finset (Fin n))).filter fun U => U.card ≤ t
  refine ⟨X,by simp [X],?_,?_,?_⟩
  · intro U h
    have a := (mem_filter.mp h).2
    exact ⟨a,fun V v => mem_filter.mpr ⟨mem_univ _,(card_le_card v).trans a⟩⟩
  · intro e
    simp [X,e.property]
  intro U _ small
  have sub : (univ.filter fun x : Fin n => x ∈ U ∨ insert x U ∉ X) ⊆ U := by
    intro x h
    exact (mem_filter.mp h).2.resolve_right fun a => a (mem_filter.mpr
      ⟨mem_univ _,(card_insert_le _ _).trans small⟩)
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans small.le)).trans size

theorem solves_of_dense (ht : 1 ≤ t) (h : DenseLaw k t κ p) : Solves k t 1 κ p := by
  obtain ⟨D,pos,n₀,a⟩ := h
  refine ⟨2*D,by omega,n₀+2*D*t,?_⟩
  intro n hn U hu g one off div F hf
  let Z := univ.filter fun e => g e = 0
  have sub : Z ⊆ U := by
    intro e he
    by_contra no
    have := (mem_filter.mp he).2
    rw [off e no] at this
    contradiction
  have small : delta (t-1) Z ≤ delta (t-1) U := by
    apply Finset.sup_le
    intro V _
    exact (degree_mono sub V.val).trans (degree_le_delta U V)
  have eq : g = loadOf (univ \ Z) := by
    funext e
    have := one e
    simp only [loadOf,Z,mem_sdiff,mem_univ,mem_filter,true_and]
    split <;> omega
  rw [eq] at div ⊢
  exact a n (by omega) _ (dense_remove ht (full (by omega))
    ((Nat.mul_le_mul_left _ small).trans hu)) div F
    ((Nat.mul_le_mul_right _ (show D ≤ 2*D by omega)).trans hf)

theorem missing_points {G : Family n 1} (host : Dense D G) :
    D * delta 0 (univ \ G) ≤ n := by
  obtain ⟨X,zero,_,rows,ext⟩ := host
  let Z := univ.filter fun x : Fin n => x ∈ (∅ : Finset (Fin n)) ∨ insert x ∅ ∉ X
  have sub : (univ \ G) ⊆ Z.image (fun x => (⟨{x},card_singleton x⟩ : Face n 1)) := by
    intro e he
    obtain ⟨x,hx⟩ := card_eq_one.mp e.property
    have h : x ∈ Z := mem_filter.mpr ⟨mem_univ _,Or.inr fun a =>
      (mem_sdiff.mp he).2 ((rows e).mpr (by rw [hx]; exact a))⟩
    exact mem_image.mpr ⟨x,h,Subtype.ext hx.symm⟩
  have b : delta 0 (univ \ G) ≤ Z.card := by
    apply Finset.sup_le
    intro U _
    exact (card_filter_le _ _).trans ((card_le_card sub).trans card_image_le)
  exact (Nat.mul_le_mul_left _ b).trans (ext ∅ zero (by simp))

theorem base (hk : 1 < k) (hκ : 1 ≤ κ) (hp : 1 ≤ p) : DenseLaw k 1 κ p := by
  cases k with
  | zero => omega
  | succ d =>
    obtain ⟨D,a,n₀,h⟩ := strength_one (d := d) (by omega) hκ hp
    refine ⟨D,a,n₀,?_⟩
    intro n hn G host div F hf
    refine h n hn _ (missing_points host) _ (fun e => by unfold loadOf; split <;> omega)
      ?_ div F hf
    intro e he
    have g : e ∈ G := by simpa using he
    simp [loadOf,g]

/-- Exactly the reserve input used for higher strengths. -/
def Reserves : Prop :=
  ∀ k t κ p, t < k → 2 ≤ t → 1 ≤ κ → 1 ≤ p → Construction k t κ p

/-- Induction on the strength of a dense complex. -/
theorem induction (res : Reserves) (hk : t < k) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hp : 1 ≤ p) :
    DenseLaw k t κ p := by
  induction t using Nat.strong_induction_on generalizing k κ p with
  | h t ih =>
    by_cases pt : t = 1
    · subst t
      exact base hk hκ hp
    apply dense_law hk ht hκ hp
    apply supply_rows hk ht (by omega)
    apply supply_faces hk ht (by omega)
    · intro r small pos l _ hl
      exact ih r small hl pos (by omega) (by omega)
    exact res _ _ _ _ hk (by omega) (by omega) (by omega)

end
end Designs.Link

public section
namespace Designs

theorem unit_of_reserves (res : Link.Reserves) : Residual.UnitRows :=
  fun _ _ _ _ hk ht a b => Link.solves_of_dense ht (Link.induction res hk ht a b)

theorem prescribing_of_construction (res : Link.Reserves) : Prescribing :=
  prescribing_of_unit (unit_of_reserves res)

end Designs
