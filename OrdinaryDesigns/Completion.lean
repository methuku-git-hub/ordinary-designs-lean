module

public import OrdinaryDesigns.Split
public import OrdinaryDesigns.Reduction

@[expose] public section
namespace Designs
open Finset
open scoped Classical
noncomputable section

variable {n k t h κ m C J K v : ℕ}

/-- The sampling consequence of Section 5.2 and the basic part of Lemma 11.
It only asks that some entry of the list is covered. -/
def SamplingAt (n k t κ J : ℕ) : Prop :=
  ∀ m : ℕ, n ≤ 2^(κ*m) → ∀ l : ℕ, 1 ≤ l → ∀ p : Fin l → Family n k,
    (∀ i, IsPacking t (p i)) → ListBound t J p →
    n^2 * (univ.filter fun x : Lists n k t m => ¬ ∃ i, p i ⊆ seen x).card ≤
      Fintype.card (Lists n k t m)

def SamplePacking : Prop :=
  ∀ k t κ : ℕ, k > t → t ≥ 2 → κ ≥ 1 →
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, SamplingAt n k t κ J

def Realizes (g : Face n t → ℕ) (F : Family n k) (x : Lists n k t m) : Prop :=
  ∃ R : Family n k, Disjoint R F ∧ R ⊆ seen x ∧ ∀ e, degree R e.val = g e

/-- The list-only consequence of Proposition 9 and thinning needed here.
There is no design or prescribed packing in this statement. -/
def ResidualAt (n k t h κ C : ℕ) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h →
  ∀ U : Family n t, C * delta (t-1) U ≤ n →
  ∀ g : Face n t → ℕ, (∀ e, g e ≤ v) → (∀ e, e ∉ U → g e = v) → Divisible k g →
  ∀ F : Family n k, C * delta t F ≤ B n k t →
  ∀ m : ℕ, n ≤ 2^(κ*m) →
    n^2 * (univ.filter fun x : Lists n k t m => ¬ Realizes g F x).card ≤
      Fintype.card (Lists n k t m)

def SolveResidual : Prop :=
  ∀ k t h κ : ℕ, k > t → t ≥ 1 → h ≥ 1 → κ ≥ 1 →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ResidualAt n k t h κ C

def Suitable (t J : ℕ) (A : Set (Family n k)) (S F : Family n k) (P : Family n k) : Prop :=
  P ∈ A ∧ IsPacking t P ∧ J * delta (t-1) P ≤ n ∧ Disjoint P F ∧
    Disjoint (covered t S) (covered t P)

theorem first_piece {S F : Family n k} {A : Set (Family n k)}
    (hk : k > t) (ht : 1 ≤ t) (hj : 4 ≤ J) (seed : SeedBounds t v J K S F)
    (hyp : PackingHyp t J K A) (sample : 2 ≤ t → SamplingAt n k t κ J)
    (sz : n ≤ 2^(κ*m)) :
    n^2 * (univ.filter fun x : Lists n k t m =>
      ¬ ∃ P, Suitable t J A S F P ∧ P ⊆ seen x).card ≤ Fintype.card (Lists n k t m) := by
  by_cases h1 : t = 1
  · have empty : Suitable t J A S F ∅ := by
      have mem := hyp.2.1 h1
      exact ⟨mem,(hyp.1 _ mem).1,(hyp.1 _ mem).2,disjoint_empty_left _,
        by simp [covered,degree]⟩
    have all (x : Lists n k t m) : ∃ P, Suitable t J A S F P ∧ P ⊆ seen x :=
      ⟨∅,empty,empty_subset _⟩
    simp [all]
  have h2 : 2 ≤ t := by omega
  obtain ⟨l,hl,p,ok,bnd⟩ := choose_packings h2 hk hj seed hyp
  have err := sample h2 m sz l hl p (fun i => (hyp.1 _ (ok i).1).1) bnd
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) err
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rintro ⟨i,sub⟩
  obtain ⟨mem,dj,rows⟩ := ok i
  exact (mem_filter.mp hx).2 ⟨p i, ⟨mem,(hyp.1 _ mem).1,(hyp.1 _ mem).2,dj,rows⟩,sub⟩

theorem rescale {r b f : ℕ} (hk : 1 ≤ K) (hj : 4 ≤ J)
    (j1 : C * (r+2) ≤ J) (j2 : C * 3 ≤ J)
    (a : J * K * b ≤ n + K * n * (r+1))
    (a' : J * K * f ≤ 2 * v + v) :
    C*b ≤ n ∧ C*f ≤ v := by
  have pos := Nat.mul_pos (show 0 < J by omega) hk
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = C * (J*K*b) := by rw [← Nat.mul_assoc, Nat.mul_comm (J*K), Nat.mul_assoc]
      _ ≤ C * (K*n + K*n*(r+1)) :=
        Nat.mul_le_mul_left _ (a.trans (Nat.add_le_add_right
          (Nat.le_mul_of_pos_left _ hk) _))
      _ = C * (r+2) * K * n := by
        rw [show K*n + K*n*(r+1) = (r+2)*(K*n) by
          rw [Nat.mul_comm (r+2), Nat.mul_succ (K*n) (r+1), Nat.add_comm]]
        simp only [Nat.mul_assoc]
      _ ≤ J*K*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ j1)
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = C * (J*K*f) := by rw [← Nat.mul_assoc, Nat.mul_comm (J*K), Nat.mul_assoc]
      _ ≤ C * (2*v+v) := Nat.mul_le_mul_left _ a'
      _ = C * 3 * v := by rw [← Nat.succ_mul, ← Nat.mul_assoc]
      _ ≤ J*K*v := Nat.mul_le_mul_right _ (j2.trans (Nat.le_mul_of_pos_right _ hk))

theorem complete_from_pieces {S F : Family n k} {A : Set (Family n k)}
    (hk : k > t) (ht : 1 ≤ t) (hn : 2 ≤ n) (hv : 1 ≤ v) (vh : v ≤ h)
    (adm : Admissible n k t v) (hj : 4 ≤ J) (hK : 1 ≤ K)
    (j1 : C * (d k t+2) ≤ J) (j2 : C * 3 ≤ J) (large : J*K*h ≤ B n k t)
    (seed : SeedBounds t v J K S F) (hyp : PackingHyp t J K A)
    (sample : 2 ≤ t → SamplingAt n k t κ J) (resid : ResidualAt n k t h κ C)
    {r s : ℕ} (rsize : n ≤ 2^(κ*r)) (ssize : n ≤ 2^(κ*s)) :
    n * (failures t (r+s) v A S F).card ≤ Fintype.card (Lists n k t (r+s)) := by
  refine two_trials (appendLists n k t r s) hn _ _
    (first_piece hk ht hj seed hyp sample rsize) ?_
  intro x hx
  have first : ∃ P, Suitable t J A S F P ∧ P ⊆ seen x := by simpa using hx
  obtain ⟨P,⟨mem,pack,small,dj,rows⟩,sub⟩ := first
  obtain ⟨le,off,div,b1,b2⟩ := demand_bounds ht hk.le hv adm seed pack small rows
  have b2' := b2.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ vh).trans large) _)
  obtain ⟨ub,fb⟩ := rescale hK hj j1 j2 b1 b2'
  have err := resid v hv vh _ ub _ le off div _ fb s ssize
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) err
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨R,fresh,haveR,solved⟩
  have both := (union_subset_union sub haveR).trans (seen_append x y)
  have badxy : appendLists n k t r s (x,y) ∈ failures t (r+s) v A S F := by
    simpa only [mem_filter,mem_univ,true_and] using hy
  exact (mem_filter.mp badxy).2
    ⟨_,assemble hv (load_union hv seed.2.1 pack rows) seed.1 mem dj fresh solved both⟩

def SolveResidualAt (k t : ℕ) : Prop :=
  ∀ h κ : ℕ, k > t → t ≥ 1 → h ≥ 1 → κ ≥ 1 →
    ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ResidualAt n k t h κ C

theorem independent_at (sample : SamplePacking) (resid : SolveResidualAt k t) :
    IndependentListsAt k t := by
  intro h κ hk ht hh hκ
  have h3 : 1 ≤ 3*κ := by omega
  obtain ⟨C,_,n₁,solve⟩ := resid h (3*κ) hk ht hh h3
  have chooseJ : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      2 ≤ t → SamplingAt n k t (3*κ) J := by
    by_cases h2 : 2 ≤ t
    · obtain ⟨j,s⟩ := sample k t (3*κ) hk h2 h3
      refine ⟨j,fun J hj => ?_⟩
      obtain ⟨n₀,b⟩ := s J hj
      exact ⟨n₀, fun n hn _ => b n hn⟩
    · exact ⟨0,fun _ _ => ⟨0,fun _ _ h => (h2 h).elim⟩⟩
  obtain ⟨j,samp⟩ := chooseJ
  refine ⟨j + 4 + C*(d k t + 2) + C*3, ?_⟩
  intro J hj K hK
  obtain ⟨n₂, get⟩ := samp J (by omega)
  refine ⟨n₁+n₂+k+J*K*h+2^κ+2, ?_⟩
  intro n hn v hv vh adm A hyp S F seed m size
  have power : 0 ≤ (2:ℕ)^κ := Nat.zero_le _
  have large : J*K*h ≤ B n k t := (choose_grows _ (k-t) (by omega)).trans
    (Nat.choose_le_choose _ (by omega))
  obtain ⟨r,s,rfl,rsize,ssize⟩ := split_size (by omega : 2^κ < n) size
  exact complete_from_pieces hk ht (by omega) hv vh adm (by omega) hK (by omega)
    (by omega) large seed hyp (get n (by omega)) (solve n (by omega)) rsize ssize

theorem independent_of_sampling_and_residual (sample : SamplePacking) (resid : SolveResidual) :
    IndependentLists := fun k t => independent_at sample (resid k t)

/-- All inputs to the full Lemma 2 left by this reduction are explicit. -/
theorem prescribing_of_sampling_residual_draws (sample : SamplePacking)
    (residual : SolveResidual) (draws : MarkedDraws) : Prescribing :=
  prescribing_of_lists_and_draws (independent_of_sampling_and_residual sample residual) draws

end
end Designs
