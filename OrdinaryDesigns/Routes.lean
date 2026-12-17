module

public import OrdinaryDesigns.Options

@[expose] public section
namespace Designs.Extension
open Finset Request
open scoped Classical
noncomputable section

variable {n k t A r C : ℕ} {P V W : Family n t} {F Q : Family n k} {e : Face n t}


/-- An extension covers the requests exactly once and draws all its other
rows from P. Each block remembers a source in W. -/
structure Routed (P W : Family n t) (F Q : Family n k) : Prop where
  fresh : Disjoint Q F
  pack : IsPacking t Q
  serve : ∀ e ∈ W, degree Q e.val = 1
  trace : ∀ B ∈ Q, ∃ e ∈ W, Through P e B

/-- The full alphabet as a list, used here just to express the deterministic
invariant of the sparse request algorithm. -/
def catalog (n : ℕ) (hk : t ≤ k) : Lists n k t (B n k t) :=
  fun e => (Sampling.alphabet hk e).symm

def Good (hk : t ≤ k) (A : ℕ) (P V W : Family n t) (F Q : Family n k) :=
  State A V W F (catalog n hk) Q ∧ ∀ B ∈ Q, ∃ e ∈ W, Through P e B

theorem next (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n) (ap : 1 ≤ A)
    (rich : 2*r ≤ (options P F e).card) (room : cost k * B n k t ≤ A*r)
    (ev : e ∈ V) (ew : e ∉ W) (ok : Good hk.le A P V W F Q) :
    ∃ M : Family n k, M.card = r ∧ ∀ B ∈ M, e.val ⊆ B.val ∧
      Good hk.le A P V (insert e W) F (insert B Q) := by
  obtain ⟨M,size,mem⟩ := choose_options hk hn ha ap rich room ok.1.cap
  refine ⟨M,size,?_⟩
  intro B hb
  obtain ⟨through,b,rfl,allow⟩ := mem B hb
  refine ⟨through.1,?_,?_⟩
  · let j := Sampling.alphabet hk.le e b
    have eq : catalog n hk.le e j = b := (Sampling.alphabet hk.le e).symm_apply_apply _
    have add := Request.extend ok.1 ev ew j (by rw [eq]; exact allow)
    rwa [eq] at add
  intro T ht
  rcases mem_insert.mp ht with rfl | past
  · exact ⟨e,mem_insert_self _ _,through⟩
  obtain ⟨f,hf,sub⟩ := ok.2 _ past
  exact ⟨f,mem_insert_of_mem hf,sub⟩

theorem tree (hk : t < k) (hn : 2*k ≤ n) (ha : A ≤ n) (ap : 1 ≤ A)
    (small : 2*A^t * delta (t-1) V ≤ n)
    (rich : ∀ e ∈ V, 2*r ≤ (options P F e).card) (room : cost k * B n k t ≤ A*r)
    (sub : W ⊆ V) :
    ∃ S : Finset (Family n k), S.card = r^W.card ∧ Branch.Spread r S ∧
      ∀ Q ∈ S, Good hk.le A P V W F Q := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨{∅},by simp,Branch.first,?_⟩
    intro Q hq
    obtain rfl := mem_singleton.mp hq
    refine ⟨⟨disjoint_empty_left _,empty_subset _,by simp [IsPacking],
      fun f _ => by simp [degree],?_⟩,by simp⟩
    rw [sdiff_empty]
    exact start ap (Subset.refl _) small
  | @insert e W ew ih =>
    obtain ⟨ev,inc⟩ := insert_subset_iff.mp sub
    obtain ⟨S,num,spread,ok⟩ := ih inc
    have menus (Q) (hq : Q ∈ S) := next hk hn ha ap (rich e ev) room ev ew (ok Q hq)
    let M (Q) := if h : Q ∈ S then (menus Q h).choose else ∅
    have spec (Q) (h : Q ∈ S) : (M Q).card = r ∧ ∀ B ∈ M Q, e.val ⊆ B.val ∧
        Good hk.le A P V (insert e W) F (insert B Q) := by
      simp only [M,dite_eq_left h]
      exact (menus Q h).choose_spec
    have fresh : Branch.Fresh S M (fun T => e.val ⊆ T.val) r := by
      refine ⟨?_,fun Q h B hb => ((spec Q h).2 B hb).1,fun Q h => (spec Q h).1⟩
      intro Q hq B hb he
      have z : degree Q e.val = 0 := by simpa [ew] using (ok Q hq).1.root e ev
      exact z.not_gt (card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,he⟩⟩)
    refine ⟨Branch.step S M,?_,fresh.advance spread,?_⟩
    · rw [fresh.size_step,num,card_insert_of_notMem ew,pow_succ]
    intro U hu
    obtain ⟨Q,hq,B,hb,rfl⟩ := Branch.mem_step.mp hu
    exact ((spec Q hq).2 _ hb).2

theorem extension_family (hk : t < k) (hn : 2*k ≤ n) (hc : 1 ≤ C)
    (big : 4*C ≤ n) (ha : capacity k C ≤ n)
    (small : 2*(capacity k C)^t * delta (t-1) W ≤ n)
    (rich : ∀ e ∈ W, Many C P F e) :
    ∃ S : Finset (Family n k), S.Nonempty ∧ Branch.Spread (fanout n k t C) S ∧
      ∀ Q ∈ S, Routed P W F Q := by
  have room := (fanout_bounds k n t hc).2
  obtain ⟨S,num,test,ok⟩ := tree hk hn ha (capacity_pos hk hc) small
    (fun e he => branches hk hc big (rich e he)) room (Subset.refl W)
  refine ⟨S,card_pos.mp (num.symm ▸ Nat.pow_pos (Nat.succ_pos _)),test,?_⟩
  intro Q hq
  obtain ⟨s,h⟩ := ok Q hq
  exact ⟨s.clean,s.pack,fun e he => by simpa [he] using s.root e he,h⟩

end
end Designs.Extension
