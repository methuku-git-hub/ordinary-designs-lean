module

public import OrdinaryDesigns.ReserveData

@[expose] public section
namespace Designs.Link
open Finset Balance Residual
open scoped Classical
noncomputable section

variable {n k t r l D E κ p : ℕ}

theorem denseAt_mono (le : D ≤ E) (h : DenseAt n k t κ p D) : DenseAt n k t κ p E :=
  fun G host div F hf => h G (Repair.weaken le host) div F ((Nat.mul_le_mul_right _ le).trans hf)

def Smaller (k t κ p : ℕ) :=
  ∀ r < t, 1 ≤ r → ∀ l ≤ k, r < l → DenseLaw l r κ p

theorem uniform (smaller : Smaller k t κ p) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, Lower n k t κ p D := by
  let I := {a : Fin t × Fin (k+1) // 1 ≤ a.1.val ∧ a.1.val < a.2.val}
  have each (i : I) : ∃ D n₀ : ℕ, ∀ n ≥ n₀, DenseAt n i.val.2.val i.val.1.val κ p D := by
    obtain ⟨a,_,b,h⟩ := smaller _ i.val.1.isLt i.property.1 _ (Nat.le_of_lt_succ i.val.2.isLt)
      i.property.2
    exact ⟨a,b,h⟩
  choose D N h using each
  refine ⟨univ.sup D + 1,by omega,univ.sup N,?_⟩
  intro n hn r hr a l hl b
  let i : I := ⟨(⟨r,hr⟩,⟨l,Nat.lt_succ_of_le hl⟩),a,b⟩
  exact denseAt_mono ((le_sup (f := D) (mem_univ i)).trans (Nat.le_add_right _ _))
    (h i n ((le_sup (f := N) (mem_univ i)).trans hn))

end
end Designs.Link

@[expose] public section
namespace Designs.Reserve
open Finset Balance Residual Link Extension
open scoped Classical
noncomputable section

variable {n t k b D C A E κ p : ℕ} {G : Family n t} {X F : Family n k}

def faceMargin (t A C : ℕ) :=
  2*(3*C) + (3*C + A^t*t)*2^t

theorem face_step (hk : t < k) (ht : 1 ≤ t) (hn : 2*(k+t) ≤ n)
    (ha : A ≤ n) (pos : 1 ≤ A) (big : 2*D*Request.cost k ≤ A)
    (room : 3*C*(d k t+1) ≤ A)
    (low : Lower n k t κ (p+(t+1)) D)
    (host : Dense (2*(3*C)) G) (dvd : Divisible k (loadOf G))
    (dc : D ≤ C) (cp : 1 ≤ C) (demand : Repair.need k t D ≤ C)
    (sparse : C * delta t F ≤ B n k t)
    (h : Data (faceMargin t A C) b G F X) :
    Reliable t κ p (fun Y => BeforeRows C b (loadOf G) F (X ∪ Y)) := by
  obtain ⟨R,P,Z,M,sub,div,tiny,ab,f,sz,rich⟩ := h
  let E := faceMargin t A C
  have hi : 2*(3*C) ≤ E := Nat.le_add_right _ _
  have ep : 1 ≤ E := by omega
  have dense := dense_remove ht host ((Nat.mul_le_mul_right _ hi).trans tiny)
  have a : (3*C + A^t*t)*(2^t*(n/E)) ≤ n := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.mul_div_le n E)
  have ready : Ready A C D κ (p+(t+1)) M (G \ R) F :=
    ⟨hk,ht,hn,ha,pos,big,room,low,dense,dc,demand,remove_div sub dvd div,
      (Nat.mul_le_mul_right _ demand).trans sparse,f.1,_,small_few ep f,
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans a,
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans a⟩
  apply (Link.clear ready).mono
  rintro Y ⟨W,inc,hd,partialW,surv⟩
  have step := partialW.keep (R := R) sdiff_disjoint inc
  rw [union_comm R (G \ R),sdiff_union_of_subset sub] at step
  have z : delta (t-1) (W ∩ Z) ≤ delta (t-1) Z := by
    apply Finset.sup_le
    intro U _
    exact (degree_mono inter_subset_right U.val).trans (degree_le_delta Z U)
  obtain ⟨Q,ok,inY,eq⟩ := step
  refine ⟨R,P,W,W ∩ Z,absorbs_mono ab subset_union_left,sdiff_disjoint.mono_left inc,
    hd,⟨Q,ok,inY.trans subset_union_right,eq⟩,inter_subset_left,?_,?_⟩
  · exact (Nat.mul_le_mul (show C ≤ E by omega) z).trans sz
  intro e he out
  exact rich e (inc he) (surv e he) (fun hz => out (mem_inter.mpr ⟨he,hz⟩))

end
end Designs.Reserve
