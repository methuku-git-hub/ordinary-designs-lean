module

public import OrdinaryDesigns.Stock

@[expose] public section
namespace Designs.Draw
open Finset
open scoped Classical
noncomputable section

variable {n k t h C J K l d : ℕ} {E : Family n t}
    {G X : Family n k} {a : Schedule h} {g g' : Stream n k} {e : Face n t}

def Isolated (h C : ℕ) (E : Family n t) (G X : Family n k) :=
  ∀ e ∈ E, e ∉ rich h C E G → ∀ f ∈ E, near X e f → e = f

def pool (h C : ℕ) (E : Family n t) (G X : Family n k) (e : Face n t) :=
  if e ∈ rich h C E G then stock h C E G e else star X e

structure Geometry (h C : ℕ) (E : Family n t) (G X : Family n k) : Prop where
  sub : G ⊆ X
  co : Codegrees C t X
  nb : LocalBound C E X
  iso : Isolated h C E G X

theorem Geometry.inc (p : Geometry h C E G X) (he : e ∈ E) :
    pool h C E G X e ⊆ X := by
  unfold pool
  split
  · exact ((stock_spec h p.sub p.co p.nb).inc e he).trans p.sub
  exact filter_subset _ _

theorem Geometry.separated (p : Geometry h C E G X) : Separated E (pool h C E G X) := by
  have s := stock_spec h p.sub p.co p.nb
  have own (e) (he : e ∈ E) (T) (ht : T ∈ pool h C E G X e) : e.val ⊆ T.val := by
    unfold pool at ht
    split at ht
    · exact s.sep.own e he T ht
    exact (mem_filter.mp ht).2
  refine ⟨own,?_,?_⟩
  · intro e he T ht f hf ft
    have path := near_one (p.inc he ht) (own e he T ht) ft
    unfold pool at ht
    split at ht
    · exact s.sep.exclusive e he T ht f hf ft
    exact p.iso e he (by assumption) f hf path
  intro e he T ht f hf U hu r rt ru
  have path : near X e f := ⟨T,mem_filter.mpr ⟨p.inc he ht,own e he T ht⟩,U,
    mem_filter.mpr ⟨p.inc hf hu,own f hf U hu⟩,r,rt,ru⟩
  by_cases re : e ∈ rich h C E G
  · by_cases rf : f ∈ rich h C E G
    · rw [pool,ite_eq_left re] at ht
      rw [pool,ite_eq_left rf] at hu
      exact s.sep.rows e he T ht f hf U hu r rt ru
    exact (p.iso f hf rf e he (near_symm path)).symm
  exact p.iso e he re f hf path

/-- The high roots draw on their fixed stock. Isolated roots may use
all incident blocks as each of them becomes available. -/
def supplyAt (a : Schedule h) (C l : ℕ) (E : Family n t) (g : Stream n k)
    (e : Face n t) (i : Stage a) :=
  pool h C E (g l) (g (cut E g (level a i))) e

def seeds (a : Schedule h) (C l : ℕ) (E : Family n t) (g : Stream n k) :=
  collect a E (supplyAt a C l E g)

theorem supply_sub (c : Ends h l d E g) (mon : ∀ i j, i ≤ j → g i ⊆ g j)
    (e : Face n t) (i : Stage a) :
    supplyAt a C l E g e i ⊆ pool h C E (g l) (g d) e := by
  simp only [supplyAt, pool]
  split
  · exact Subset.refl _
  exact filter_subset_filter _ (mon _ _ (cut_ready (c.top i)).2.1)

theorem supply_full (c : Ends h l d E g) (p : Geometry h C E (g l) (g d))
    (he : e ∈ E) (i : Stage a) : level a i ≤ (supplyAt a C l E g e i).card := by
  unfold supplyAt pool
  split
  · rename_i he'
    rw [(stock_spec h p.sub p.co p.nb).size e,ite_eq_left he']
    exact (level_bounds a i).2
  exact (cut_ready (c.top i)).1 e he

theorem seeds_congr (c : Ends h l d E g) (a : Schedule h) (C : ℕ) (i : Stage a)
    (init : g' l = g l) (eq : ∀ j ≤ cut E g (level a i), g' j = g j) :
    seeds a C l E g' i = seeds a C l E g i := by
  apply collect_congr
  intro e _ j hj
  have le : cut E g (level a j) ≤ cut E g (level a i) := c.mono a hj
  unfold supplyAt
  rw [cut_congr (c.top j) (fun r hr => eq r (hr.trans le)),init,eq _ le]

variable {F : Family n k} {x : History n k} {m : ℕ} {Y : Pair n k t m a}

theorem build_seeds (c : Ends h l d E (trace E F x))
    (p : Geometry h C E (trace E F x l) (trace E F x d))
    (thin : Thin J K h E (trace E F x d))
    (pos : ∀ j e r, e ∉ E → (Y.2 j e r).val ∉ F → (Y.2 j e r).val ∈ through F x l) :
    Passed t J K a F (seeds a C l E (trace E F x)) E Y x
      (fun i => cut E (trace E F x) (level a i)) := by
  let g := trace E F x
  have sub (e : Face n t) (_ : e ∈ E) (i : Stage a) :=
    supply_sub (C := C) c (fun _ _ h => trace_mono _ _ _ h) e i
  have each := collect_properties p.separated thin sub (fun _ he => p.inc he)
    (fun _ he i => supply_full c p he i)
  have avail (i : Stage a) : seeds a C l E g i ⊆ through F x (cut E g (level a i)) := by
    apply biUnion_subset.mpr
    intro e he
    apply (slices_sub i).trans
    apply sdiff_subset.trans
    apply Subset.trans _ (show g (cut E g (level a i)) ⊆ through F x (cut E g (level a i))
      from filter_subset _ _)
    unfold supplyAt pool
    split
    · exact ((stock_spec h p.sub p.co p.nb).inc e he).trans (trace_mono _ _ _ (c.after i).le)
    exact filter_subset _ _
  exact ⟨collect_disjoint p.separated sub,
    fun i => disjoint_left.mpr fun _ ht => (mem_sdiff.mp (avail i ht)).2,
    fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2.1,
    fun i => (each i).2.2.2,avail,c.mono a,c.early,
    fun i j e r he hf => through_mono F x (c.after i).le (pos j e r he hf)⟩

end
end Designs.Draw
