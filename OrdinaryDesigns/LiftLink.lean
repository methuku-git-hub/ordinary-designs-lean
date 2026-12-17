module

public import OrdinaryDesigns.LinkBans

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n t k r l A : ℕ} {G : Family n t} {S : Finset (Fin n)}
  {F : Family n k} {w : Finset (Fin n) → ℕ} {D : Family n l}

def extendBy (k : ℕ) (S : Finset (Fin n)) (D : Family n l) : Family n k :=
  univ.filter fun T => ∃ V ∈ D, T.val = S ∪ V.val

theorem extend_pack (ht : S.card+r = t) (pack : IsPacking r D) :
    IsPacking t (extendBy k S D) := by
  apply Finset.sup_le
  intro e _
  have size : r ≤ (e.val \ S).card := by
    have a : e.val.card ≤ (e.val \ S).card + S.card := card_le_card_sdiff_add_card
    rw [e.property] at a
    omega
  obtain ⟨U,sub,hU⟩ := exists_subset_card_eq size
  let u : Face n r := ⟨U,hU⟩
  have lift (T : Face n k) (h : T ∈ (extendBy k S D).filter fun T => e.val ⊆ T.val) :
      ∃ V ∈ D.filter (fun V => u.val ⊆ V.val), T.val = S ∪ V.val := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨V,hV,eq⟩ := (mem_filter.mp a).2
    rw [eq] at b
    exact ⟨V,mem_filter.mpr ⟨hV,fun x hx =>
      (mem_union.mp (b (mem_sdiff.mp (sub hx)).1)).resolve_left (mem_sdiff.mp (sub hx)).2⟩,eq⟩
  apply card_le_one.mpr
  intro T hT W hW
  obtain ⟨V,hV,a⟩ := lift T hT
  obtain ⟨Z,hZ,b⟩ := lift W hW
  have eq := card_le_one.mp ((degree_le_delta D u).trans pack) V hV Z hZ
  rw [eq] at a
  exact Subtype.ext (a.trans b.symm)

theorem rows_present (eq : ∀ u, degree D u.val = loadOf (through r S G) u)
    {V : Face n l} (hv : V ∈ D) : ∀ u : Face n r, u.val ⊆ V.val → u ∈ through r S G := by
  intro u hu
  have p : 0 < degree D u.val := card_pos.mpr ⟨V,mem_filter.mpr ⟨hv,hu⟩⟩
  rw [eq,loadOf] at p
  split at p
  · assumption
  omega

theorem block_disjoint (ht : S.card+r = t) (hr : 1 ≤ r) (rl : r ≤ l)
    (eq : ∀ u, degree D u.val = loadOf (through r S G) u)
    {V : Face n l} (hv : V ∈ D) : Disjoint S V.val := by
  apply disjoint_left.mpr
  intro x hs hx
  obtain ⟨u,sub,inc⟩ := row_between rl V (singleton_subset_iff.mpr hx) (by simpa)
  exact disjoint_left.mp (apart ht (rows_present eq hv u inc)) hs (singleton_subset_iff.mp sub)

theorem extend_cover (ht : S.card+r = t) (hl : S.card+l = k) (hr : 1 ≤ r) (rl : r ≤ l)
    (eq : ∀ u, degree D u.val = loadOf (through r S G) u)
    (e : Face n t) (he : e ∈ G) (s : S ⊆ e.val) : e ∈ covered t (extendBy k S D) := by
  let u := cut ht e s
  have h : u ∈ through r S G := (cut_mem ht s).mpr he
  have p : 0 < degree D u.val := by rw [eq,loadOf,ite_eq_left h]; exact Nat.one_pos
  obtain ⟨V,a⟩ := card_pos.mp p
  obtain ⟨hv,inc⟩ := mem_filter.mp a
  let T := joinFace hl V (block_disjoint ht hr rl eq hv)
  have hT : T ∈ extendBy k S D := mem_filter.mpr ⟨mem_univ _,V,hv,rfl⟩
  exact Thin.cover_mem.mpr ⟨T,hT,(cut_spec ht e s).subset.trans (union_subset_union (Subset.refl _) inc)⟩

structure Cover (A : ℕ) (w : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (G : Family n t) (F X B : Family n k) : Prop where
  leg : B ⊆ legal G F
  use : B ⊆ X
  pack : IsPacking t B
  root : ∀ T ∈ B, S ⊆ T.val
  safe : ∀ T ∈ B, Safe A t w S T
  done : ∀ e ∈ G, S ⊆ e.val → e ∈ covered t B

theorem lift (ht : S.card+r = t) (hl : S.card+l = k) (hr : 1 ≤ r) (rl : r ≤ l)
    {X : Family n k}
    (clean : Disjoint D (bans A l r w S G F))
    (use : extendBy k S D ⊆ X)
    (eq : ∀ u, degree D u.val = loadOf (through r S G) u) :
    Cover A w S G F X (extendBy k S D) := by
  have ok (T) (h : T ∈ extendBy k S D) : T ∈ legal G F ∧ Safe A t w S T := by
    obtain ⟨V,hv,a⟩ := (mem_filter.mp h).2
    exact allowed_block a (disjoint_left.mp clean hv) (rows_present eq hv)
  have pack : IsPacking r D := by
    apply Finset.sup_le
    intro u _
    rw [eq,loadOf]
    split <;> omega
  refine ⟨fun _ h => (ok _ h).1,use,extend_pack ht pack,?_,fun _ h => (ok _ h).2,
    extend_cover ht hl hr rl eq⟩
  intro T h
  obtain ⟨V,_,a⟩ := (mem_filter.mp h).2
  rw [a]
  exact subset_union_left

end
end Designs.Link
