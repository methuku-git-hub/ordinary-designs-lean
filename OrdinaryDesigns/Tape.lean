module

public import OrdinaryDesigns.DrawPrefix
public import OrdinaryDesigns.Marked

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k m q b h t : ℕ} {a : Schedule h}

/-- The auxiliary label includes the row marks and all fresh randomness.
Each possible block word is equally likely. -/
def tapes (b n k m : ℕ) := (univ : Finset (Fin b)) ×ˢ words n k m

def space (q : ℕ) (F : Family n k) := (univ : Finset (Fin q)) ×ˢ orders F

variable (F : Family n k) (e : Fin q ≃ ↥(tapes b n k m))

def play (z : Sample q n k) : Sample b n k :=
  ((e z.1).val.1,(shuffle F (e z.1).val.2 z.2).1)

def spare (z : Sample q n k) := (shuffle F (e z.1).val.2 z.2).2

theorem play_mem {z : Sample q n k} (hz : z ∈ space q F) :
    play F e z ∈ tapes b n k m := by
  have hw := (mem_product.mp hz).2
  have len := mem_words.mp (mem_product.mp (e z.1).property).2
  exact mem_product.mpr ⟨mem_univ _,mem_words.mpr ((preserves hw _).1.trans len)⟩

/-- Exact joint law on the whole raw sample space, with no conditioning on
the favourable event used for the probability estimates. -/
theorem play_count (A : Finset (Sample b n k)) (sub : A ⊆ tapes b n k m) :
    ((space q F).filter fun z => play F e z ∈ A).card = A.card * (orders F).card := by
  rw [← card_product]
  apply card_bij (fun z _ => (play F e z,spare F e z))
  · intro z hz
    obtain ⟨hz,ok⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨ok,(preserves (mem_product.mp hz).2 _).2⟩
  · intro z hz y hy eq
    have h1 := (mem_product.mp (mem_filter.mp hz).1).2
    have h2 := (mem_product.mp (mem_filter.mp hy).1).2
    have x1 := mem_words.mp (mem_product.mp (e z.1).property).2
    have x2 := mem_words.mp (mem_product.mp (e y.1).property).2
    obtain ⟨h,h'⟩ := Prod.mk.inj eq
    obtain ⟨h3,h4⟩ := Prod.mk.inj h
    obtain ⟨eq1,eq2⟩ := recover h1 h2 (x1.trans x2.symm) (Prod.ext h4 h')
    exact Prod.ext (e.injective (Subtype.ext (Prod.ext h3 eq1))) eq2
  · rintro ⟨⟨l,x⟩,v⟩ hz
    obtain ⟨ha,hv⟩ := mem_product.mp hz
    have hx := (mem_product.mp (sub ha)).2
    obtain ⟨⟨y,w⟩,h,eq⟩ := (shuffle_bij F m).2.2
      (show (x,v) ∈ words n k m ×ˢ orders F from mem_product.mpr ⟨hx,hv⟩)
    obtain ⟨hy,hw⟩ := mem_product.mp h
    let i : Fin q := e.symm ⟨(l,y),mem_product.mpr ⟨mem_univ _,hy⟩⟩
    have ei : (e i).val = (l,y) := by simp [i]
    change shuffle F y w = (x,v) at eq
    have g : play F e (i,w) = (l,x) := by simp [play,ei,eq]
    exact ⟨(i,w),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hw⟩,g.symm ▸ ha⟩,
      Prod.ext g (by simp [spare,ei,eq])⟩

theorem play_error {u : ℕ} (A : Finset (Sample b n k))
    (err : 2*u * (tapes b n k m \ A).card ≤ (tapes b n k m).card) :
    2*u * (space q F \ (space q F).filter fun z => play F e z ∈ A).card ≤
      (space q F).card := by
  have eq : (space q F \ (space q F).filter fun z => play F e z ∈ A) =
      (space q F).filter fun z => play F e z ∈ tapes b n k m \ A := by
    ext z
    by_cases hz : z ∈ space q F
    · simp [hz,play_mem F e hz]
    simp [hz]
  have all := play_count F e (tapes b n k m) (Subset.refl _)
  rw [filter_true_of_mem (fun z hz => play_mem F e hz)] at all
  rw [eq,play_count F e _ sdiff_subset, ← Nat.mul_assoc, all]
  exact Nat.mul_le_mul_right _ err

theorem play_law {d : ℕ} {γ : Type} (A : Finset (Sample b n k)) (sub : A ⊆ tapes b n k m)
    {D : Sample b n k → γ} {E : Sample b n k → Family n t}
    {Y : Sample b n k → Batch n k t d a × Batch n k t d a} (law : ReservedLaw A D E Y) :
    ReservedLaw ((space q F).filter fun z => play F e z ∈ A)
      (D ∘ play F e) (E ∘ play F e) (Y ∘ play F e) := by
  intro z hz
  obtain ⟨c,hc⟩ := law _ (mem_filter.mp hz).2
  refine ⟨(orders F).card*c,?_⟩
  intro T
  let W := (fiber A D (D (play F e z))).filter fun w => Y w ∈ T
  have s : W ⊆ tapes b n k m := (filter_subset _ _).trans ((filter_subset _ _).trans sub)
  have eq : ((fiber ((space q F).filter fun x => play F e x ∈ A)
      (D ∘ play F e) ((D ∘ play F e) z)).filter fun w => (Y ∘ play F e) w ∈ T) =
      (space q F).filter fun x => play F e x ∈ W := by
    ext x
    simp [fiber,W,and_assoc]
  rw [eq,play_count F e W s,Nat.mul_comm W.card]
  unfold W
  rw [hc,Nat.mul_assoc]
  rfl

end
end Designs.Draw
