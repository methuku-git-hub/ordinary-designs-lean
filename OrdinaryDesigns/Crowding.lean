module

public import OrdinaryDesigns.Paths
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {n k t d C h l m : ℕ} {θ : ℝ} {F : Family n k}

theorem all_rows {P : Face n t → Word n k t d → Prop} {Q : Word n k t d → Prop}
    {r : ℝ} (bad : ∀ x, Q x → ∃ e, P e x)
    (each : ∀ e, chance (P e) ≤ r) : chance Q ≤ N n t * r := by
  apply (union_chance (s := univ) (P := P) (fun x hx =>
    let ⟨e,p⟩ := bad x hx; ⟨e,mem_univ _,p⟩)).trans
  apply (sum_le_sum (fun e _ => each e)).trans_eq
  rw [sum_const,card_univ,face_count,nsmul_eq_mul]

def crowdCost (n k t h m C l d : ℕ) (θ : ℝ) :=
  (N n t : ℝ) * ((price n k t d (2*C) ^ 2)^C * markCost n t h m C C l θ)

theorem crowding (hk : t ≤ k) (hn : k ≤ n) (ld : l ≤ d) (ht : 0 ≤ θ) (h m C : ℕ) :
    chance (fun x : Word n k t d =>
      ¬ LocalBound C (exceptional l h m C x) (H (history x) d)) ≤
      crowdCost n k t h m C l d θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk hn
  apply all_rows (P := fun e => cluster h m C l e ∅ C)
  · intro x bad
    unfold LocalBound at bad
    push Not at bad
    obtain ⟨e,he⟩ := bad
    exact ⟨e,cluster_of_many _ _ _ _ _ (empty_subset _) (by simpa using he.le)⟩
  intro e
  rw [← blank_prob]
  exact cluster_estimate hk hn ld e ht (by simp) (by simp [blank]) _ _

def lowPairCost (n k t h m C l d : ℕ) (θ : ℝ) :=
  (N n t : ℝ) * (price n k t d 2 ^ 2 * pairCost n k t h m C l θ)

theorem isolation (hk : t < k) (hn : k ≤ n) (ld : l ≤ d) (ht : 0 ≤ θ)
    (budget : 4*b k t*(delta t F + jointQuota k t h C m) ≤ B n k t)
    (sep : 4*b k t * Designs.d k t ≤ n-t) :
    chance (fun x : Word n k t d =>
      let E := exceptional l h m C x
      ¬ Isolated h C E (trace E F (history x) l) (H (history x) d)) ≤
      lowPairCost n k t h m C l d θ := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  let P := fun (e f : Face n t) (x : Word n k t d) => e ≠ f ∧
    degree (through F (history x) l) e.val < threshold k t h C ∧ f ∈ exceptional l h m C x
  apply all_rows (P := fun e x => ∃ f, near (H (history x) d) e f ∧ P e f x)
  · intro x bad
    simp only [Isolated] at bad
    push Not at bad
    obtain ⟨e,he,low,f,hf,path,ne⟩ := bad
    refine ⟨e,f,path,ne,lt_of_not_ge (fun ge => low ?_),hf⟩
    exact mem_filter.mpr ⟨he,by rw [trace_degree he]; exact ge⟩
  intro e
  rw [← blank_prob]
  apply path_probe hk.le hn (L := 2) (by simp [blank]) e (P e) (exp_pos _).le
  intro f D le
  by_cases ne : e ≠ f
  · apply le_trans _ (pair_tail hk hn ld ht budget sep ne D (by simpa [blank] using le))
    exact D.prob_mono fun _ hx => hx.2
  simp only [Fixing.prob,chance,P,ne,false_and,bit_no not_false,expect_const_zero]
  exact (exp_pos _).le

variable {α : Type} [Fintype α] [Nonempty α]

def occurrences (A : α → Prop) (S : Finset (Fin d)) (x : Fin d → α) :=
  S.filter fun j => A (x j)

theorem frequent (D : Fixing α d) (A : α → Prop) (w : ℕ) :
    D.prob (fun x => w ≤ (occurrences A (univ \ D.used) x).card) ≤
      ((d : ℝ) * chance A)^w := by
  induction w generalizing D with
  | zero => rw [pow_zero]; exact chance_le _
  | succ w ih =>
    rw [pow_succ']
    apply D.first_new (A := A) (R := fun j x =>
      w ≤ (occurrences A (univ \ insert j D.used) x).card)
    · intro x hx
      obtain ⟨j,hj⟩ := card_pos.mp ((Nat.succ_pos w).trans_le hx)
      obtain ⟨mem,yes⟩ := mem_filter.mp hj
      refine ⟨j,(mem_sdiff.mp mem).2,yes,?_⟩
      have eq : occurrences A (univ \ insert j D.used) x =
          (occurrences A (univ \ D.used) x).erase j := by
        ext i
        simp [occurrences,and_assoc]
      rw [eq,card_erase_of_mem hj]; omega
    · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (chance_nonneg _)) _
    exact fun j _ u _ => ih (D.add j u)

def commonCost (n k t C d : ℕ) :=
  (N n t : ℝ) * (N n t * ((d : ℝ) * ((b k t : ℝ) / N n t *
    (Designs.d k t / ((n-t : ℕ) : ℝ)))) ^ C)

theorem common_draws (hk : t < k) (hn : k ≤ n) (d C : ℕ) :
    chance (fun x : Word n k t d => ¬ Pairs C x) ≤ commonCost n k t C d := by
  let : Nonempty (Flag n k t) := nonempty_flag hk.le hn
  let P := fun e f (x : Word n k t d) => e ≠ f ∧ C ≤ (common x e f).card
  apply all_rows (P := fun e x => ∃ f, P e f x)
  · intro x bad
    unfold Pairs at bad
    push Not at bad
    obtain ⟨e,f,ne,lt⟩ := bad
    exact ⟨e,f,ne,lt.le⟩
  intro e
  apply all_rows (P := P e) (fun _ h => h)
  intro f
  by_cases ne : e ≠ f
  · have bnd := frequent (blank (Flag n k t) d) (together e f) C
    rw [blank_prob] at bnd
    simp only [blank,sdiff_empty] at bnd
    apply le_trans _ (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg d) (chance_nonneg _))
      (mul_le_mul_of_nonneg_left (together_mass hk hn ne) (Nat.cast_nonneg d)) C)
    apply le_trans _ bnd
    refine chance_mono fun x hx => ?_
    have eq : occurrences (together e f) univ x = common x e f := by
      ext j; rw [occurrences,common,mem_filter,mem_filter]; rfl
    rw [eq]; exact hx.2
  simp only [chance,P,ne,false_and,bit_no not_false,expect_const_zero]
  positivity

end
end Designs.Draw
