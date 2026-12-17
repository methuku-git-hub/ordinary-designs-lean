module

public import OrdinaryDesigns.GridMatching

@[expose] public section
namespace Designs.Transversal
open Finset
open scoped Classical
noncomputable section

variable {n r d : ℕ} {W : Family n 1}


variable {k : ℕ}

/-- The family of legal partitions transversal to the fixed classes. -/
def partitions (p : Grid W r d) (F : Family n (d+1)) :=
  (tables (bans p F) ∅).image (matching p)

theorem partition_bound (p : Grid W r d) (F T : Family n (d+1))
    (hp : 0 < r^d) (s : Sparse (bans p F)) :
    (r^d)^T.card * ((partitions p F).filter fun Q => T ⊆ Q).card ≤
      (2*16^d)^T.card * (partitions p F).card := by
  by_cases test : T ⊆ univ.image (encode p)
  · obtain ⟨U,_,rfl⟩ := subset_image_iff.mp test
    have use : ((partitions p F).filter fun Q => U.image (encode p) ⊆ Q) ⊆
        (tables (bans p F) U).image (matching p) := by
      intro Q hQ
      obtain ⟨h,sub⟩ := mem_filter.mp hQ
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1,?_⟩,rfl⟩
      exact fun e he => mem_matching.mp (sub (mem_image_of_mem _ he))
    rw [card_image_of_injective _ (encode_inj p)]
    apply (Nat.mul_le_mul_left _ ((card_le_card use).trans card_image_le)).trans
    simpa only [partitions,card_image_of_injective _ (matching_inj p)] using spread hp _ U s
  have zero : ((partitions p F).filter fun Q => T ⊆ Q) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Q hQ
    obtain ⟨h,sub⟩ := mem_filter.mp hQ
    obtain ⟨A,_,rfl⟩ := mem_image.mp h
    apply test
    apply sub.trans
    intro B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (mem_univ _)
  rw [zero,card_empty,mul_zero]
  exact Nat.zero_le _

/-- An exactly covering matching outside F. -/
def Perfect (W : Family n 1) (F Q : Family n k) :=
  Disjoint Q F ∧ IsPacking 1 Q ∧ ∀ e, degree Q e.val = Residual.loadOf W e

theorem uniform_partitions (F : Family n (d+1)) (size : W.card = (d+1)*r)
    (hr : 0 < r) (small : 4*((d+1)*delta 1 F) ≤ r^d) :
    ∃ S : Finset (Family n (d+1)), S.Nonempty ∧ (∀ Q ∈ S, Perfect W F Q) ∧
      ∀ T : Family n (d+1), (r^d)^T.card * (S.filter fun Q => T ⊆ Q).card ≤
        (2*16^d)^T.card * S.card := by
  let p : Grid W r d := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,size])
  have s := sparse_bans p small
  refine ⟨partitions p F,(exists_table (Nat.pow_pos hr) _ s).image _,?_,
    fun T => partition_bound p F T (Nat.pow_pos hr) s⟩
  intro Q hQ
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hQ
  exact ⟨avoids ha,packing p A,degrees p A⟩

end
end Designs.Transversal
