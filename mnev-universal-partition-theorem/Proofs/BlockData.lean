module

public import Proofs.Records

@[expose] public section

namespace Mnev.Table
open Side
variable {X J K : Type}

structure Block (X K : Type) where
  l : X
  r : X
  u : X
  v : X
  mode : Option X
  probe : Option K

def Block.cd (d : Block X K) : Edge X K :=
  match d.mode with
  | none => .vertical .gt
  | some t => .slope .lt t none

def Block.edge (d : Block X K) : Side → Side → Edge X K
  | A, B => .vertical .lt
  | B, A => .vertical .gt
  | A, C => .slope .gt d.l none
  | C, A => .slope .lt d.l none
  | A, D => .slope .gt d.u none
  | D, A => .slope .lt d.u none
  | B, C => .slope .gt d.r none
  | C, B => .slope .lt d.r none
  | B, D => .slope .gt d.v d.probe
  | D, B => .slope .lt d.v d.probe
  | C, D => d.cd
  | D, C => d.cd.flip
  | _, _ => .vertical .eq

def slot : Side → ℕ
  | A => 0
  | B => 1
  | C => 2
  | D => 3

def cyclic (u v w : Side) : Ordering :=
  let i := slot u
  let j := slot v
  let k := slot w
  if i = j ∨ j = k ∨ i = k then .eq
  else if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then .lt else .gt

variable [LinearOrder X]

def data (W : Program X J K) : J ⊕ K → Block X K
  | .inl j =>
    let r := W.rule j
    ⟨r.l,r.r,r.u,r.v,r.mode,none⟩
  | .inr k =>
    let r := W.test k
    ⟨r.l,r.r,r.u,r.s,none,some k⟩

end Mnev.Table

@[expose] public noncomputable section

namespace Mnev.Table
open Side
variable {X J K : Type}

lemma cyclic_eq (q : Quad) (a : Scale) (i j k : Side) :
    cyclic i j k = tri (q.point a i) (q.point a j) (q.point a k) := by
  have cyl (u v w : H) (e : tri u v w = .lt) :
      tri v w u = .lt ∧ tri w u v = .lt ∧ tri v u w = .gt ∧
      tri w v u = .gt ∧ tri u w v = .gt := by
    rw [← rot u v,rot w u,swap v u,swap w v,← rot u v,swap u w,rot w u,e]
    decide
  have du (u v : H) : tri u v v = .eq := by rw [rot,dup]
  have dt (u v : H) : tri u v u = .eq := by rw [← rot u,dup]
  have a1 := cyl _ _ _ (q.abc a)
  have a2 := cyl _ _ _ (q.abd a)
  have a3 := cyl _ _ _ (q.acd a)
  have a4 := cyl _ _ _ (q.bcd a)
  cases i <;> cases j <;> cases k <;>
    simp only [dup,du,dt,Quad.abc,Quad.abd,Quad.acd,Quad.bcd,a1,a2,a3,a4] <;> rfl

variable [LinearOrder X] [OrderBot X] [OrderTop X] {W : Program X J K} {x : X → ℝ}

lemma directions (h : Run W x) (a : Scale) (j : J ⊕ K) (s t : Side) :
    Direction (x ⊤) x ((h.blocks j).point a s) ((h.blocks j).point a t) ((data W j).edge s t) := by
  let q := h.blocks j
  let p := q.point a
  let d := data W j
  have rise {i k : Side} {u : X} {z : ℝ} (hz : z = x u) (up : Up (p i) (p k) z) :
      Direction (x ⊤) x (p i) (p k) (.slope .gt u (none : Option K)) := by
    subst z
    exact ⟨x u,h.pos _,h.mono.monotone le_top,⟨up.1.ne',up.2⟩,
      (pos_iff.mpr (sub_pos.mpr up.1)).symm,fun _ _ => rfl⟩
  have ab : Direction (x ⊤) x (p A) (p B) (Edge.vertical (K := K) .lt) :=
    ⟨(q.span_AB a).1,(neg_iff.mpr (sub_neg.mpr (q.span_AB a).2)).symm⟩
  have ac := rise (u := d.l) (i := A) (k := C) (by cases j <;> rfl) (q.span_AC a)
  have ad := rise (u := d.u) (i := A) (k := D) (by cases j <;> rfl) (q.span_AD a)
  have bc := rise (u := d.r) (i := B) (k := C) (by
    cases j <;> simp [q,d,data,Run.blocks,Rule.quad,Probe.quad]) (q.span_BC a)
  have bd : Direction (x ⊤) x (p B) (p D) (.slope .gt d.v d.probe) := by
    have up := q.span_BD a
    refine ⟨q.u+q.h,?_,?_,⟨up.1.ne',up.2⟩,(pos_iff.mpr (sub_pos.mpr up.1)).symm,?_⟩
    · cases j with
      | inl j => simpa [q,Run.blocks,Rule.quad] using h.pos (W.rule j).v
      | inr k => exact (h.pos _).trans ((W.test k).low h.mono).le
    · cases j with
      | inl j => simpa [q,Run.blocks,Rule.quad] using h.mono.monotone (le_top (a := (W.rule j).v))
      | inr k => exact (h.valid k).le.trans (h.mono.monotone le_top)
    intro b hb
    cases j with
    | inl j => simp [q,d,data,Run.blocks,Rule.quad]
    | inr k =>
      let c := W.test k
      have ne : b ≠ c.s := hb.resolve_left (by simp [d,data])
      rcases c.isolate b ne with e|e
      · exact (pos_iff.mpr (sub_pos.mpr ((h.mono.monotone e).trans_lt (c.low h.mono)))).trans
          (pos_iff.mpr (sub_pos.mpr (h.mono (e.trans_lt c.us)))).symm
      exact (neg_iff.mpr (sub_neg.mpr ((h.valid k).trans_le (h.mono.monotone e)))).trans
        (neg_iff.mpr (sub_neg.mpr (h.mono (c.sw.trans_le e)))).symm
  have cd : Direction (x ⊤) x (p C) (p D) d.cd := by
    have vert (e : q.h = q.g) : Direction (x ⊤) x (p C) (p D) (Edge.vertical (K := K) .gt) :=
      ⟨(q.span_equal a e).1,(pos_iff.mpr (sub_pos.mpr (q.span_equal a e).2)).symm⟩
    cases j with
    | inr k => exact vert rfl
    | inl j =>
      let r := W.rule j
      have e : r.holds x := h.follows j
      change Direction _ _ _ _ (match r.mode with | none => .vertical .gt | some t => .slope .lt t none)
      unfold Rule.holds at e
      cases z : r.mode with
      | none => rw [z] at e; exact vert e
      | some t =>
        rw [z] at e
        exact (rise (u := t) (i := D) (k := C) rfl (q.span_ratio a (h.mono (r.small t z)) e)).flip
  have diag (i) : Direction (x ⊤) x (p i) (p i) (Edge.vertical (K := K) .eq) :=
    ⟨rfl,by simp⟩
  cases s <;> cases t
  · exact diag _
  · exact ab
  · exact ac
  · exact ad
  · exact ab.flip
  · exact diag _
  · exact bc
  · exact bd
  · exact ac.flip
  · exact bc.flip
  · exact diag _
  · exact cd
  · exact ad.flip
  · exact bd.flip
  · exact cd.flip
  · exact diag _

end Mnev.Table
