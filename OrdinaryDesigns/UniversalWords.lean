module

public import OrdinaryDesigns.CorrectWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Words.Layout
open Finset Residual Reserve Real
open scoped Classical
noncomputable section

variable {n t k : ℕ} {ι α : Type} [Fintype ι] {E : Finset (α × α)}
  {F X : Family n k} {mask : ι → α → Family n t}
  (d : Layout E F mask) {S : Finset ι} {f : ι → α × α}
  {G W : Family n t} {L : Finset (ι → α)}

theorem fixed_base (edges : ∀ i ∉ S, f i ∈ E)
    (inside : d.pieces S ⊆ G) (sub : W ⊆ d.rows S) :
    G \ ((d.pieces S \ W) ∪ d.core S f) = (G \ (d.pieces S ∪ d.core S f)) ∪ W := by
  have live : W ⊆ d.pieces S := sub.trans (d.rows_sub S)
  have sep : Disjoint (d.core S f) W := by
    apply disjoint_left.mpr
    intro e he w
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    have no := (mem_sdiff.mp hi).2
    exact disjoint_left.mp (d.disjoint_parts S no) (d.common _ _ (edges _ no) h) (live w)
  ext e
  by_cases a : e ∈ W
  · simp [a,inside (live a),disjoint_right.mp sep a]
  simp [a]

/-- The auxiliary blocks are fixed before the choice of the states.
The background rows J are the same for all assignments. -/
theorem universal [Nonempty α] (ht : t ≤ k) (h : Realises mask G F X L)
    (cert : Cert E univ L S) :
    ∃ f : ι → α × α, (∀ i ∉ S, f i ∈ E) ∧ d.rows S ⊆ G ∧
      ∃ J ⊆ G, Disjoint J (d.rows S) ∧
        Universal (S.image d.tile) (d.rows S) J F (X ∪ d.extra S f) := by
  obtain ⟨f,edge,ext⟩ := cert
  have edges (i) (hi : i ∉ S) := edge i (mem_univ _) hi
  have inside : d.pieces S ⊆ G := by
    have empty : Tilewise k (S.image d.tile) ∅ := by
      intro T _ j _ U
      simp [loadOf]
    obtain ⟨w,hw,B,_,eq⟩ := d.reduce_holes edges ext (empty_subset _) empty
    have sub := (h _ hw).1
    rw [eq,sdiff_empty] at sub
    exact subset_union_left.trans (subset_union_left.trans sub)
  refine ⟨f,edges,(d.rows_sub S).trans inside,G \ (d.pieces S ∪ d.core S f),sdiff_subset,
    sdiff_disjoint.mono_right ((d.rows_sub S).trans subset_union_left),?_⟩
  intro W sub good
  obtain ⟨w,hw,B,inc,eq⟩ := d.reduce_holes edges ext sub good
  obtain ⟨a,b⟩ := h w hw
  rw [eq] at a b
  rw [← d.fixed_base edges inside sub]
  apply d.restore ht edges inc (subset_union_right.trans a)
  have diff (V Z : Family n t) : G \ (V ∪ Z) = (G \ V) \ Z := by ext; simp [and_assoc]
  rwa [diff] at b

/-- The first sample supplies X. Only the extra packing recorded by f
needs to be found in the second sample. Any further pruning of S is
permitted before choosing that packing. -/
def Supports (d : Layout E F mask) (G : Family n t) (X : Family n k) (S : Finset ι) :=
  ∃ f : ι → α × α, (∀ i ∉ S, f i ∈ E) ∧ d.rows S ⊆ G ∧
    ∃ J ⊆ G, Disjoint J (d.rows S) ∧
      Universal (S.image d.tile) (d.rows S) J F (X ∪ d.extra S f)

theorem activate [Fintype α] {D : Family n k} {σ : ℝ} {P : Finset ι → Prop}
    (ht : t ≤ k) (conn : Connected E) (p : 2 ≤ Fintype.card α)
    (pos : 0 < σ) (le : σ ≤ 1)
    (h : Realises mask G F D L)
    (size : 2^(D \ X).card * ((Fintype.card α : ℝ)^Fintype.card ι *
      exp (-(σ^2 * Fintype.card ι))) ≤ L.card)
    (mark : exp (-(σ^2 * Fintype.card ι)) < pr univ (1 / Fintype.card α) P) :
    ∃ Y, P Y ∧ ∃ V ⊆ Y, ((Y \ V).card : ℝ) < 4*σ*Fintype.card ι ∧
      ∀ S ⊆ V, d.Supports G X S := by
  obtain ⟨K,_,G',inside,real,count⟩ := freeze h X
  have a : (L.card : ℝ) ≤ 2^(D \ X).card * (K.card : ℝ) := by exact_mod_cast count
  have sz := le_of_mul_le_mul_left (size.trans a) (by positivity)
  obtain ⟨Y,good,V,sub,cert,bound⟩ := select conn p pos le sz mark
  refine ⟨Y,good,V,sub,bound,?_⟩
  intro S s
  have ne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f,edges,rows,J,inc,dj,ok⟩ := d.universal ht real (down conn p s cert)
  exact ⟨f,edges,rows.trans inside,J,inc.trans inside,dj,ok⟩

end
end Designs.Words.Layout
