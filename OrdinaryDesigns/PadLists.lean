module

public import OrdinaryDesigns.Padding
import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Designs.Pad
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {z n t k m : ℕ}

/-- Swap with the restricted draw exactly when the unrestricted draw
is in the smaller alphabet. -/
def exchange (i : α ↪ β) (x : α) (y : β) : α × β :=
  if h : ∃ u, i u = y then (h.choose,i x) else (x,y)

theorem exchange_in (i : α ↪ β) (x u : α) : exchange i x (i u) = (u,i x) := by
  have h : ∃ v, i v = i u := ⟨u,rfl⟩
  rw [exchange,dite_eq_left h,i.injective h.choose_spec]

theorem exchange_twice (i : α ↪ β) (x : α) (y : β) :
    exchange i (exchange i x y).1 (exchange i x y).2 = (x,y) := by
  by_cases h : ∃ u, i u = y
  · obtain ⟨u,rfl⟩ := h
    rw [exchange_in,exchange_in]
  simp [exchange,h]

theorem exchange_old (i : α ↪ β) {x u : α} {y : β} (eq : (exchange i x y).2 = i u) :
    u = x := by
  have h := exchange_twice i x y
  rw [eq,exchange_in] at h
  exact congrArg Prod.fst h

def extend {γ : β → Type} (i : α ↪ β) (f : ∀ x, γ (i x))
    (g : ∀ y, γ y) (y : β) : γ y :=
  if h : ∃ x, i x = y then h.choose_spec ▸ f h.choose else g y

theorem extend_in {γ : β → Type} (i : α ↪ β) (f : ∀ x, γ (i x))
    (g : ∀ y, γ y) (x : α) : extend i f g (i x) = f x := by
  have h : ∃ u, i u = i x := ⟨x,rfl⟩
  rw [extend,dite_eq_left h]
  have cast_eq (y : α) (eq : i y = i x) : (eq ▸ f y : γ (i x)) = f x := by
    have e := i.injective eq
    subst y
    rfl
  exact cast_eq _ h.choose_spec

def letter (h : n ≤ z) (e : Face n t) (k : ℕ) : Candidate k e ↪ Candidate k (up h t e) where
  toFun T := ⟨up h k T.val,(up_subset h).mpr T.property⟩
  inj' := fun _ _ eq => Subtype.ext ((up h k).injective (congrArg Subtype.val eq))

abbrev Samples (n z k t m : ℕ) := Lists n k t m × Lists z k t m

def both (h : n ≤ z) (p : Samples n z k t m) (e : Face n t) (j : Fin m) :=
  exchange (letter h e k) (p.1 e j) (p.2 (up h t e) j)

def pair (h : n ≤ z) (p : Samples n z k t m) : Samples n z k t m :=
  (fun e j => (both h p e j).1,
   extend (γ := fun e : Face z t => Fin m → Candidate k e) (up h t)
     (fun e j => (both h p e j).2) p.2)

theorem pair_old (h : n ≤ z) (p : Samples n z k t m) (e : Face n t) (j : Fin m) :
    (pair h p).2 (up h t e) j = (both h p e j).2 := by
  simp only [pair,extend_in]

theorem pair_twice (h : n ≤ z) (p : Samples n z k t m) :
    pair h (pair h p) = p := by
  have back (e : Face n t) (j : Fin m) :
      both h (pair h p) e j = (p.1 e j,p.2 (up h t e) j) := by
    unfold both
    rw [pair_old]
    exact exchange_twice _ _ _
  apply Prod.ext
  · funext e j
    exact congrArg Prod.fst (back e j)
  funext f j
  by_cases old : ∃ e, up h t e = f
  · obtain ⟨e,rfl⟩ := old
    rw [pair_old,back]
  simp only [pair,extend,dite_eq_right old]

/-- No old block can be used in the enlarged sample unless it occurs
in a list on the original order. -/
theorem pair_seen (h : n ≤ z) (p : Samples n z k t m) {T : Face n k}
    (mem : up h k T ∈ seen (pair h p).2) : T ∈ seen p.1 := by
  obtain ⟨f,_,h1⟩ := mem_biUnion.mp mem
  obtain ⟨j,_,eq⟩ := mem_image.mp h1
  have inc := ((pair h p).2 f j).property
  rw [eq] at inc
  obtain ⟨e,rfl⟩ := (old_face h).mp (inc.trans (up_old h _))
  let u : Candidate k e := ⟨T,(up_subset h).mp inc⟩
  have g : ((pair h p).2 (up h t e) j) = letter h e k u := Subtype.ext eq
  rw [pair_old] at g
  have r : u = p.1 e j := exchange_old (letter h e k) (y := p.2 (up h t e) j) g
  exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val r.symm⟩⟩

theorem lists_pos (hk : t ≤ k) (hn : k ≤ z) : 0 < Fintype.card (Lists z k t m) := by
  have each (e : Face z t) : Nonempty (Candidate k e) := by
    apply Fintype.card_pos_iff.mp
    unfold Candidate
    rw [Fintype.card_subtype]
    change 0 < degree (univ : Family z k) e.val
    rw [full_degree e hk]
    exact Nat.choose_pos (Nat.sub_le_sub_right hn t)
  exact Fintype.card_pos_iff.mpr ⟨fun e _ => Classical.choice (each e)⟩

theorem transfer {M κ : ℕ} {P : Family n k → Prop} {Q : Family z k → Prop}
    (h : n ≤ z) (size : z ≤ n^2) (hk : t ≤ k) (hn : k ≤ z)
    (law : Residual.Reliable t (2*κ) M Q)
    (good : ∀ X Y, (∀ T, up h k T ∈ Y → T ∈ X) → Q Y → P X) :
    Residual.Reliable t κ M P := by
  intro m hm
  have bound : z ≤ 2^(2*κ*m) := by
    apply size.trans
    have pow := Nat.pow_le_pow_left hm 2
    rw [← pow_mul, Nat.mul_comm (κ*m), ← Nat.mul_assoc] at pow
    exact pow
  let U := univ.filter fun x : Lists n k t m => ¬ P (seen x)
  let V := univ.filter fun y : Lists z k t m => ¬ Q (seen y)
  have sub : (U ×ˢ (univ : Finset (Lists z k t m))).card ≤
      ((univ : Finset (Lists n k t m)) ×ˢ V).card := by
    apply card_le_card_of_injOn (pair h)
    · intro p hp
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fun ok => ?_⟩⟩
      exact (mem_filter.mp (mem_product.mp hp).1).2 (good _ _ (fun _ => pair_seen h p) ok)
    intro x _ y _ eq
    exact (pair_twice h x).symm.trans ((congrArg (pair h) eq).trans (pair_twice h y))
  rw [card_product,card_product,card_univ,card_univ] at sub
  apply Nat.le_of_mul_le_mul_right _ (lists_pos (m := m) hk hn)
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ sub).trans
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right V.card (Nat.pow_le_pow_left h _)).trans
    (law m bound))

end
end Designs.Pad
