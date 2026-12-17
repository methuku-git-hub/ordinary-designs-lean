module

public import OrdinaryDesigns.Observe
public import OrdinaryDesigns.Near

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

set_option synthInstance.maxSize 512

variable {n k t h d l C m J K κ u : ℕ} {a : Schedule h} {F : Family n k}
    {x y : Word n k t d} {E : Family n t}
    (T : Face n k)

def accept (T : Face n k) (t d m : ℕ) (a : Schedule h) (F : Family n k) (l C J K : ℕ) :=
  (tapes (Count n k t d m a) n k d).filter (fun z =>
    checked F l h m C J K (decode (t := t) (d := d) (m := m) (a := a) T z).1)

theorem replace_on_tapes (a : Schedule h) (l C J K : ℕ) (F : Family n k) :
    Replaceable (accept T t d m a F l C J K)
      (fun z : Input n k t d m a => record F l h m C (decode T z).1)
      (fun z : Input n k t d m a => exceptional l h m C (decode T z).1)
      (fun z : Input n k t d m a => outputs l C (decode T z)) := by
  refine ⟨fun z Y => encode (overwrite l C (decode T z) Y),?_⟩
  intro z hz
  obtain ⟨mem,ok⟩ := mem_filter.mp hz
  refine ⟨extract_reserved (decode T z).2.2 ok.1,?_⟩
  intro Y hy
  obtain ⟨good,same,out,back⟩ := overwrite_law ok Y hy
  refine ⟨mem_filter.mpr ⟨encode_mem _,?_⟩,?_,?_,?_⟩
  · rw [decode_encode]; exact good
  · simp only [decode_encode]; exact same
  · simp only [decode_encode]; exact out
  simp only [decode_encode,back,encode_decode T mem]

theorem replay_on_tapes (z : Input n k t d m a)
    (hz : z ∈ accept T t d m a F l C J K) :
    let v := decode T z
    ∃ c, Passed t J K a F (chosen F a l m C v.1)
        (exceptional l h m C v.1) (outputs l C v) z.2 c ∧
    ∀ i, ∀ y : History n k, y.take (c i) = z.2.take (c i) →
      let w := decode (t := t) (d := d) (m := m) (a := a) T (z.1,y)
      exceptional l h m C w.1 = exceptional l h m C v.1 ∧
        outputs l C w = outputs l C v ∧ ∀ j ≤ i, chosen F a l m C w.1 j = chosen F a l m C v.1 j := by
  intro v
  obtain ⟨mem,ok⟩ := mem_filter.mp hz
  let E := exceptional l h m C v.1
  let g := trace E F (history v.1)
  refine ⟨fun i => cut E g (level a i),?_,?_⟩
  · have e : history v.1 = z.2 := decode_history T mem
    have p := build_seeds (Y := outputs l C v) ok.2.1 ok.2.2.1 ok.2.2.2
      (extract_early v.2.2 ok.1 F)
    exact e ▸ p
  intro i y hy
  have same := decode_before T z hy
  exact prefix_law (w := decode T (show Input n k t d m a from (z.1,y))) ok i same.1 same.2

include T in
theorem tapes_total (a : Schedule h) (t d m : ℕ) :
    (tapes (Count n k t d m a) n k d).card =
    Fintype.card (Word n k t d) * Fintype.card (Pair n k t m a) := by
  have z := tape_count T (fun _ : Word n k t d => True) a m
  simpa using z

theorem tapes_failure (a : Schedule h) (ld : l ≤ d)
    (est : 2*u * (univ.filter (fun x : Word n k t d => ¬ typical F l h m C J K x)).card ≤
      Fintype.card (Word n k t d)) :
    2*u * (tapes (Count n k t d m a) n k d \ accept T t d m a F l C J K).card ≤
      (tapes (Count n k t d m a) n k d).card := by
  let p := fun x : Word n k t d => ¬ typical F l h m C J K x
  have sub : tapes (Count n k t d m a) n k d \ accept T t d m a F l C J K ⊆
      (tapes (Count n k t d m a) n k d).filter
        (fun z => p (decode (m := m) (a := a) T z).1) := by
    intro z hz
    obtain ⟨hz,no⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨hz,fun good => no (mem_filter.mpr ⟨hz,checked_of_typical ld good⟩)⟩
  apply (Nat.mul_le_mul_left _ (card_le_card sub)).trans
  have e := tape_count T p a m
  rw [tapes_total T a t d m]
  refine (Nat.mul_le_mul_left _ (le_of_eq (Eq.trans ?_ e))).trans ?_
  · congr 2
  rw [← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) est)
  congr 3

theorem checks_of_typical (hk : t ≤ k) (hn : k ≤ n) (a : Schedule h)
    (ld : l ≤ d) (size : n ≤ 2^(κ*m))
    (est : 2*u * (univ.filter (fun x : Word n k t d => ¬ typical F l h m C J K x)).card ≤
      Fintype.card (Word n k t d)) : IndependentChecks t J K κ u a F := by
  have q : 0 < Fintype.card (Face n k) := by rw [face_count]; exact Nat.choose_pos hn
  let T := Classical.choice (Fintype.card_pos_iff.mp q)
  let : Nonempty (Flag n k t) := ⟨⟨(Sampling.root hk T,T),Sampling.incident hk T⟩⟩
  let : Nonempty (Lists n k t m) := Fintype.card_pos_iff.mp (Pad.lists_pos hk hn)
  let r := fun z : Input n k t d m a => decode T z
  refine ⟨m,size,d,Count n k t d m a,?_,fun z => chosen F a l m C (r z).1,
    fun z => exceptional l h m C (r z).1,fun z => outputs l C (r z),
    accept T t d m a F l C J K,filter_subset _ _,tapes_failure T a ld est,
    ⟨_,fun z => record F l h m C (r z).1,?_,replace_on_tapes (d := d) (m := m) (t := t) T a l C J K F⟩,
    fun z hz => replay_on_tapes (l := l) (C := C) (F := F) (J := J) (K := K) (d := d) (m := m) (t := t) (a := a) T z hz⟩
  · rw [tapes_total T a t d m]
    have h₁ : 0 < Fintype.card (Word n k t d) := Fintype.card_pos
    have h₂ : 0 < Fintype.card (Pair n k t m a) := Fintype.card_pos
    exact Nat.mul_pos h₁ h₂
  intro z w eq
  dsimp only [chosen] at *
  rw [eq]
  exact ⟨rfl,congrArg Prod.fst eq⟩

end
end Designs.Draw
