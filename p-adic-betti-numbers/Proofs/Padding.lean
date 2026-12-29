module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Data.Nat.ModEq

@[expose] public noncomputable section

namespace PadicBetti.Covers

/-- Two orientations of the boundary of one face. -/
def orientation {A : Type} (w : List (A × Bool)) (b : Bool) :=
  if b then w else FreeGroup.invRev w

/-- Any oriented subword occupying at least a sixth of its relator
determines the relator, its orientation and the marked starting position.
The positions are read modulo the length. In particular shorter periods
of a single relator are excluded. -/
def Sixth {A I : Type} (f : I → List (A × Bool)) : Prop :=
  (∀ i, 0 < (f i).length ∧ FreeGroup.IsCyclicallyReduced (f i)) ∧
  ∀ (i j : I) (u v : Bool) (k l m : ℕ), k < (f i).length → l < (f j).length →
    (f i).length ≤ 6*m →
    (∀ t < m, (orientation (f i) u)[(k+t)%(f i).length]? =
      (orientation (f j) v)[(l+t)%(f j).length]?) → i=j ∧ u=v ∧ k=l

namespace Padding

variable {A I : Type} {n : ℕ} (P : I → Fin n → A) (W : I → List (A × Bool))

def strip (i : I) (b : Bool) := List.ofFn fun r => (P i r,b)

/-- Private letters occur once positively before the core and once
negatively after it, in the same order. Their exponent sums vanish. -/
def pad (i : I) := strip P i true ++ W i ++ strip P i false

theorem length_strip (i : I) (b : Bool) : (strip P i b).length = n := List.length_ofFn

theorem length_pad (i : I) : (pad P W i).length = n + (W i).length + n := by
  simp [pad,length_strip,Nat.add_assoc]

theorem length_orientation (w : List (A × Bool)) (u : Bool) :
    (orientation w u).length = w.length := by
  cases u <;> simp [orientation,FreeGroup.invRev]

def index (u : Bool) (r : Fin n) : Fin n :=
  if u then r else ⟨n-1-r.val,by omega⟩

theorem rev_pad (i : I) (u : Bool) :
    orientation (pad P W i) u =
      List.ofFn (fun r : Fin n => (P i (index u r),true)) ++ orientation (W i) u ++
      List.ofFn (fun r : Fin n => (P i (index u r),false)) := by
  have E (b : Bool) : FreeGroup.invRev (strip P i b) =
      List.ofFn (fun r : Fin n => (P i (index false r),!b)) := by
    apply List.ext_getElem
    · simp [FreeGroup.invRev,length_strip]
    intro j hj h
    simp [FreeGroup.invRev,strip,List.getElem_reverse,index]
  cases u
  · simp [orientation,pad,FreeGroup.invRev_append,E]
  · simp [orientation,pad,index,strip]

theorem front (i : I) (u : Bool) (r : Fin n) :
    (orientation (pad P W i) u)[r.val]? = some (P i (index u r),true) := by
  rw [rev_pad]
  simp [List.getElem?_append,r.isLt]

theorem back (i : I) (u : Bool) (r : Fin n) :
    (orientation (pad P W i) u)[n+(W i).length+r.val]? = some (P i (index u r),false) := by
  rw [rev_pad]
  simp [length_orientation,r.isLt,Nat.add_assoc]

theorem core (i : I) (u : Bool) (t : ℕ) (ht : t < (W i).length) :
    (orientation (pad P W i) u)[n+t]? = (orientation (W i) u)[t]? := by
  rw [rev_pad]
  simp [List.getElem?_append,length_orientation,ht]

variable (nlarge : 2 ≤ n) (inj : ∀ i j r s, P i r = P j s → i=j ∧ r=s)
  (free : ∀ i x, x ∈ W i → ∀ j r, x.1 ≠ P j r) (red : ∀ i, FreeGroup.IsReduced (W i))

include free in
theorem no_core (i : I) (u : Bool) (t : ℕ) (j : I) (r : Fin n) (b : Bool) :
    (orientation (W i) u)[t]? ≠ some (P j r,b) := by
  intro h
  have e := List.mem_of_getElem? h
  cases u
  · simp [orientation,FreeGroup.invRev] at e
    exact free i _ e j r rfl
  · exact free i _ (by simpa [orientation] using e) j r rfl

include inj free in
theorem recover (i : I) (u : Bool) (k : ℕ) (hk : k < (pad P W i).length)
    (j : I) (r : Fin n) (b : Bool)
    (h : (orientation (pad P W i) u)[k]? = some (P j r,b)) :
    i=j ∧ k = (if b then 0 else n+(W i).length) + (index u r).val := by
  have H (s : Fin n) : index u (index u s) = s := by
    cases u <;> simp [index,Fin.ext_iff]; omega
  rw [length_pad] at hk
  by_cases h₁ : k < n
  · rw [front P W i u ⟨k,h₁⟩] at h
    obtain ⟨e,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ e
    simp [H]
  by_cases h₂ : k < n + (W i).length
  · have e := core P W i u (k-n) (by omega)
    rw [show n+(k-n)=k by omega] at e
    exact (no_core P W free i u _ j r b (e.symm.trans h)).elim
  · let s : Fin n := ⟨k-(n+(W i).length),by omega⟩
    have e := back P W i u s
    rw [show n+(W i).length+s.val = k by dsimp [s]; omega] at e
    obtain ⟨e',rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ e'
    simp [H,s]
    omega

theorem strip_reduced (i : I) (b : Bool) : FreeGroup.IsReduced (strip P i b) := by
  rw [FreeGroup.IsReduced,List.isChain_iff_getElem]
  simp [strip]

include nlarge in
theorem head_strip (i : I) (b : Bool) :
    (strip P i b).head? = some (P i ⟨0,by omega⟩,b) := by
  simp [List.head?_eq_getElem?,strip,show 0<n by omega]

include nlarge in
theorem tail_strip (i : I) (b : Bool) :
    (strip P i b).getLast? = some (P i ⟨n-1,by omega⟩,b) := by
  simp [List.getLast?_eq_getElem?,strip,show n-1<n by omega]

include nlarge inj free red in
theorem cyclic (i : I) : FreeGroup.IsCyclicallyReduced (pad P W i) := by
  have ends : P i ⟨n-1,by omega⟩ ≠ P i ⟨0,by omega⟩ := by
    intro h
    have e := congrArg Fin.val (inj _ _ _ _ h).2
    simp at e
    omega
  constructor
  · refine List.IsChain.append ?_ (strip_reduced P i false) ?_
    · apply List.IsChain.append (strip_reduced P i true) (red i)
      intro x hx y hy h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_getLast? hx)
      exact (free i _ (List.mem_of_mem_head? hy) i j h.symm).elim
    · intro x hx y hy h
      rw [List.getLast?_append,tail_strip P nlarge] at hx
      rw [head_strip P nlarge] at hy
      obtain rfl := Option.some.inj hy
      cases hw : (W i).getLast? with
      | none =>
        rw [hw] at hx
        obtain rfl := Option.some.inj hx
        exact (ends h).elim
      | some a =>
        rw [hw] at hx
        obtain rfl := Option.some.inj hx
        exact (free i a (List.mem_of_mem_getLast? hw) i _ h).elim
  · simp [pad,List.getLast?_append,List.head?_append,head_strip P nlarge,
      tail_strip P nlarge,ends]

end Padding
end PadicBetti.Covers
