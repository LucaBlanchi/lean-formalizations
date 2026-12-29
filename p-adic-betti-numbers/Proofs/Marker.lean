module

public import Proofs.Pattern

@[expose] public noncomputable section

namespace PadicBetti.Power

open FreeGroup
variable {I A : Type} [DecidableEq A]

abbrev Base (I A : Type) := (I × Bool) ⊕ A

def left (i : I) : Base I A := .inl (i,true)
def right (i : I) : Base I A := .inl (i,false)

def cap (i : I) : L (Base I A) :=
  [(left i,true),(right i,true),(left i,false),(right i,false)]

def payload (x : FreeGroup A) : L (Base I A) :=
  x.toWord.map fun t => (Sum.inr t.1,t.2)

lemma paint (x : FreeGroup A) :
    FreeGroup.IsReduced (payload (I:=I) x) := by
  simp only [FreeGroup.IsReduced,payload,List.isChain_map,Sum.inr.injEq]
  exact isReduced_toWord

lemma opposite (x : FreeGroup A) : payload (I:=I) x⁻¹ = invRev (payload x) := by
  simp [payload,toWord_inv,invRev,List.map_reverse,Function.comp_def]

lemma no_paint (x : FreeGroup A) (a : I × Bool) (b : Bool) :
    (Sum.inl a,b) ∉ payload x := by simp [payload]

lemma cap_pos (x : FreeGroup A) (i : I) : IsCyclicallyReduced (cap i ++ payload x) := by
  constructor
  · refine List.IsChain.append ?_ (paint x) ?_
    · simp [cap,left,right,List.isChain_cons_cons]
    intro a ha b hb
    have e : a = (right i,false) := by simpa [cap] using ha.symm
    subst a
    intro he
    have hb' := List.mem_of_mem_head? hb
    have ht : (right i,b.2) ∈ payload x := by rwa [show right i = b.1 from he, Prod.mk.eta]
    exact (no_paint x _ _ ht).elim
  · by_cases h : payload (I:=I) x = []
    · simp [h,cap,left,right]
    rw [List.getLast?_append_of_ne_nil _ h]
    intro a ha b hb
    have e : b = (left i,true) := by simpa [cap] using hb.symm
    subst b
    intro he
    have ha' := List.mem_of_mem_getLast? ha
    have ht : (left i,a.2) ∈ payload x := by rwa [← show a.1 = left i from he, Prod.mk.eta]
    exact (no_paint x _ _ ht).elim

lemma cap_neg (x : FreeGroup A) (i : I) :
    IsCyclicallyReduced (payload x ++ invRev (cap i)) := by
  constructor
  · apply List.IsChain.append (paint x)
    · simp [cap,left,right,invRev,List.isChain_cons_cons]
    intro a ha b hb
    have e : b = (right i,true) := by simpa [cap,invRev] using hb.symm
    subst b
    intro he
    have ha' := List.mem_of_mem_getLast? ha
    have ht : (right i,a.2) ∈ payload x := by rwa [← show a.1 = right i from he, Prod.mk.eta]
    exact (no_paint x _ _ ht).elim
  · by_cases h : payload (I:=I) x = []
    · simp [h,cap,left,right,invRev]
    rw [List.head?_append_of_ne_nil _ h]
    intro a ha b hb
    have e : a = (left i,false) := by simpa [cap,invRev] using ha.symm
    subst a
    intro he
    have hb' := List.mem_of_mem_head? hb
    have ht : (left i,b.2) ∈ payload x := by rwa [show left i = b.1 from he, Prod.mk.eta]
    exact (no_paint x _ _ ht).elim

def prefixing (w : I → FreeGroup A) : Pattern I (Base I A) where
  r := left
  s := right
  block := fun (i,t) => if t then cap i ++ payload (w i) else
    payload (w i)⁻¹ ++ invRev (cap i)
  lead := fun (i,t) => if t then [] else payload (w i)⁻¹ ++ [(right i,true)]
  back := fun (i,t) => if t then [(left i,false),(right i,false)] ++ payload (w i)
    else [(left i,false)]
  rinj := by intro i j h; simpa [left] using h
  clean := by simp [left,right]
  layout := by rintro ⟨i,_|_⟩ <;> simp [cap,invRev]
  first := by intro i; rintro ⟨j,_|_⟩ <;> simp [left,right,no_paint]
  last := by intro i; rintro ⟨j,_|_⟩ <;> simp [left,right,no_paint]
  cyclic := by
    rintro ⟨i,_|_⟩
    · exact cap_neg _ _
    · exact cap_pos _ _
  dual := by
    rintro ⟨i,_|_⟩ <;> simp [flip,opposite,invRev_append,invRev_invRev]

def comm {G : Type} [Group G] (a b : G) := a*b*a⁻¹*b⁻¹

lemma prefixing_W (w : I → FreeGroup A) (i : I) :
    (prefixing w).W i =
      comm (of (left i)) (of (right i)) * FreeGroup.map Sum.inr (w i) := by
  change mk (cap (A:=A) i) * mk (payload (w i)) = _
  rw [show mk (payload (I:=I) (w i)) = FreeGroup.map Sum.inr (mk (w i).toWord) from rfl,
    mk_toWord]
  rfl

end PadicBetti.Power
