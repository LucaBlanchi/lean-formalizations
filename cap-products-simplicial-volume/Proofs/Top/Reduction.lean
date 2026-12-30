module

public import Proofs.Top.Mayer

/-! Moving a cycle off a contractible chart when the intersection has no reduced class one degree below. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

def Reduced : {m : ℕ} → Sc X m → Prop := fun {m} c => match m,c with
  | 0,c => aug c = 0
  | _+1,c => bd c = 0

def Acyclic (U : Set X) (m : ℕ) := ∀ c : Sc X m, Inside U c → Reduced c → Fills U c

def Reduces (U V : Set X) (m : ℕ) := ∀ c : Sc X m, Inside U c → Cycle c →
  ∃ b, Inside V b ∧ Cycle b ∧ Fills U (c+b)

lemma reduced_bd (c : Sc X (m+1)) : Reduced (bd c) := by
  cases m with
  | zero => exact aug_bd _
  | succ => exact bd_bd _

lemma Contraction.acyclic (h : Contraction U) (m : ℕ) : Acyclic U m := by
  cases m with
  | zero => exact fun _ hc p => h.fill_zero hc p
  | succ m => exact h.high

lemma reduce_step (p : Cover U V) (t : High U (m+1)) (h : Acyclic (U ∩ V) m) :
    Reduces (U ∪ V) V (m+1) := by
  intro c hc e
  obtain ⟨z,q⟩ := p.cut hc e
  obtain ⟨a,b,u,v,r,s,w⟩ := q.witness
  obtain ⟨d,k,g⟩ := h _ q.inside (r ▸ reduced_bd a)
  have f := t (a+d) (u.add (inside_mono k Set.inter_subset_left))
    (show bd (a+d)=0 by rw [map_add,r,g,twice])
  refine ⟨b+d,v.add (inside_mono k Set.inter_subset_right),?_,?_⟩
  · change bd (b+d) = 0
    rw [map_add,s,g,twice]
  have y := w.add (f.mono Set.subset_union_left)
  rw [add_assoc c,add_add_add_comm,twice,zero_add] at y
  exact y

lemma reduce_zero (p : Cover U V) (t : Acyclic U 0) (h : (U ∩ V).Nonempty) :
    Reduces (U ∪ V) V 0 := by
  intro c hc _
  obtain ⟨x,hx⟩ := h
  obtain ⟨k,g⟩ := (p.small hc).exists
  have eq : iterate k c = c := by
    clear g
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_step,sd_zero,ih]
  rw [eq] at g
  obtain ⟨a,b,u,v,e⟩ := split_small g
  let y : Sing X 0 := run.symm (ContinuousMap.const _ x)
  let d := aug a • cell y
  have s : Inside (U ∩ V) d := by
    intro z hz
    have q : z = y := by
      by_contra q
      exact Finsupp.mem_support_iff.mp hz (by simp [d,cell,Finsupp.single_eq_of_ne q])
    subst z
    intro r
    rw [show y = run.symm (ContinuousMap.const _ x) from rfl,Equiv.apply_symm_apply]
    exact hx
  have f := t (a+d) (u.add (inside_mono s Set.inter_subset_left))
    (show aug (a+d) = 0 by rw [map_add,show d = aug a • cell y from rfl,map_smul,aug_cell,smul_eq_mul,mul_one,twice])
  refine ⟨b+d,v.add (inside_mono s Set.inter_subset_right),by trivial,?_⟩
  rw [e,←add_assoc,add_assoc a,twice,add_zero]
  exact f.mono Set.subset_union_left

namespace Reduces
variable (p : Reduces U V m) (t : V ⊆ U)
include p t

lemma high (h : High V m) : High U m := by
  intro c hc e
  obtain ⟨b,r,s,w⟩ := p c hc e
  exact w.cancel ((h b r s).mono t)

lemma thin (h : Thin V m) : Thin U m := by
  intro c d hc hd e f
  obtain ⟨b,r,s,w⟩ := p c hc e
  obtain ⟨a,g,l,y⟩ := p d hd f
  rcases h _ _ r g s l with q|q|q
  · exact .inl (w.cancel (q.mono t))
  · exact .inr (.inl (y.cancel (q.mono t)))
  have z := w.add y
  rw [add_add_add_comm] at z
  exact .inr (.inr (z.cancel (q.mono t)))

omit p in
lemma connected (p : Reduces U V 0) (h : Acyclic V 0) : Acyclic U 0 := by
  intro c hc e
  obtain ⟨b,r,_,w⟩ := p c hc (by trivial)
  obtain ⟨d,w',q⟩ := w
  have g := aug_bd d
  change aug c = 0 at e
  rw [q,map_add,e,zero_add] at g
  exact (Fills.cancel ⟨_,w',q⟩ ((h b r g).mono t))

end Reduces

end CapVolume.Top
