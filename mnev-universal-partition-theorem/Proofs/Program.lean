module

public import Proofs.Triangles

@[expose] public noncomputable section

namespace Mnev
open Side

structure Rule (X : Type) [LinearOrder X] where
  l : X
  r : X
  u : X
  v : X
  mode : Option X
  lr : l < r
  uv : u < v
  lu : l < u
  small : ∀ t, mode = some t → t < l

structure Probe (X : Type) [LinearOrder X] where
  l : X
  r : X
  u : X
  s : X
  w : X
  lr : l < r
  ru : r ≤ u
  us : u < s
  sw : s < w
  isolate : ∀ t, t ≠ s → t ≤ u ∨ w ≤ t

variable {X J K : Type} [LinearOrder X]

def Rule.holds (c : Rule X) (x : X → ℝ) : Prop :=
  match c.mode with
  | none => x c.v - x c.u = x c.r - x c.l
  | some t => (x c.v - x c.u)*(x t - x c.l) = (x c.r - x c.l)*(x t - x c.u)

def Probe.v (p : Probe X) (x : X → ℝ) := x p.u + (x p.r - x p.l)
def Probe.valid (p : Probe X) (x : X → ℝ) := p.v x < x p.w
def Probe.output (p : Probe X) (x : X → ℝ) := sgn (x p.s - p.v x)

structure Program (X J K : Type) [LinearOrder X] where
  rule : J → Rule X
  test : K → Probe X
  disjoint : Function.Injective (fun k => (test k).s)

variable [OrderBot X]

structure Run (P : Program X J K) (x : X → ℝ) : Prop where
  mono : StrictMono x
  origin : x ⊥ = 0
  follows : ∀ j, (P.rule j).holds x
  valid : ∀ k, (P.test k).valid x

variable {W : Program X J K} {x x' : X → ℝ}

lemma Run.pos (h : Run W x) (t : X) : 0 ≤ x t := by
  rw [← h.origin]; exact h.mono.monotone bot_le

omit [OrderBot X] in
lemma Rule.ord (c : Rule X) (h : StrictMono x) (e : c.holds x) : x c.r < x c.v := by
  have lu := h c.lu
  unfold holds at e
  cases h' : c.mode with
  | none => rw [h'] at e; linarith
  | some t =>
    rw [h'] at e
    have ll := h (c.small t h')
    have lr := h c.lr
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr lr) (sub_pos.mpr lu),
      mul_nonneg (sub_nonneg.mpr (show x c.v - x c.u ≤ x c.r - x c.l by linarith))
        (sub_nonneg.mpr ll.le)]

def Rule.quad (c : Rule X) (h : StrictMono x) (e : c.holds x) : Quad :=
  ⟨x c.l,x c.u,x c.r - x c.l,x c.v - x c.u,sub_pos.mpr (h c.lr),sub_pos.mpr (h c.uv),
   h c.lu,by linarith [c.ord h e]⟩

def Probe.quad (p : Probe X) (h : StrictMono x) : Quad :=
  ⟨x p.l,x p.u,x p.r - x p.l,x p.r - x p.l,sub_pos.mpr (h p.lr),sub_pos.mpr (h p.lr),
   h (p.lr.trans_le p.ru),by linarith [h (p.lr.trans_le p.ru)]⟩

def Run.blocks (h : Run W x) : J ⊕ K → Quad :=
  Sum.elim (fun j => (W.rule j).quad h.mono (h.follows j)) (fun k => (W.test k).quad h.mono)

abbrev Lab (X J K : Type) := E X (J ⊕ K)
def Program.read (W : Program X J K) (k : K) := (W.test k).s
def testId (J : Type) {K : Type} (k : K) : J ⊕ K := .inr k

variable [OrderTop X]

omit [OrderBot X] in
lemma slopes_at (h : StrictMono x) (h' : StrictMono x') (l : ∀ t, 0 ≤ x t) (l' : ∀ t, 0 ≤ x' t)
    (t : X) (U : X → Prop) : Slopes (x ⊤) (x' ⊤) x x' U (x t) (x' t) :=
  ⟨⟨l _,h.monotone le_top⟩,⟨l' _,h'.monotone le_top⟩,fun b _ => mono_sub h h' t b⟩

omit [OrderBot X] in
lemma slopes_probe (p : Probe X) {v v' : ℝ} (h : StrictMono x) (h' : StrictMono x')
    (l : ∀ t, 0 ≤ x t) (l' : ∀ t, 0 ≤ x' t)
    (u : x p.u < v) (w : v < x p.w) (u' : x' p.u < v') (w' : v' < x' p.w) {U : X → Prop}
    (hu : ∀ t, U t → t ≠ p.s) : Slopes (x ⊤) (x' ⊤) x x' U v v' := by
  refine ⟨⟨(l _).trans u.le,w.le.trans (h.monotone le_top)⟩,
    ⟨(l' _).trans u'.le,w'.le.trans (h'.monotone le_top)⟩,fun b hb => ?_⟩
  rcases p.isolate b (hu b hb) with a|a
  · rw [pos_iff.mpr (sub_pos.mpr ((h.monotone a).trans_lt u)),
      pos_iff.mpr (sub_pos.mpr ((h'.monotone a).trans_lt u'))]
  rw [neg_iff.mpr (sub_neg.mpr (w.trans_le (h.monotone a))),
    neg_iff.mpr (sub_neg.mpr (w'.trans_le (h'.monotone a)))]

omit [OrderBot X] [OrderTop X] in
lemma Probe.low (p : Probe X) (h : StrictMono x) : x p.u < p.v x := by
  unfold Probe.v; linarith [h p.lr]

lemma Run.fit (h : Run W x) (h' : Run W x') (i : J ⊕ K) :
    Fit (x ⊤) (x' ⊤) x x' (fun _ => True) (fun _ => True)
      (fun b => ∃ k, testId J k = i ∧ W.read k = b) (h.blocks i) (h'.blocks i) := by
  have l := slopes_at h.mono h'.mono h.pos h'.pos
  rcases i with j|k
  · let c := W.rule j
    have e : c.holds x := h.follows j
    have e' : c.holds x' := h'.follows j
    change Fit _ _ _ _ _ _ _ (c.quad h.mono e) (c.quad h'.mono e')
    refine ⟨fun _ _ => l c.l _,fun _ _ => ?_,fun _ _ => l c.u _,fun _ _ => ?_,fun _ _ => ?_⟩
    · simp only [Rule.quad,add_sub_cancel]; exact l c.r _
    · simp only [Rule.quad,add_sub_cancel]; exact l c.v _
    · cases hw : c.mode with
      | none =>
        apply Or.inl
        constructor
        · exact (show c.holds x ↔ _ by simp only [Rule.holds,hw,Rule.quad]).mp e
        · exact (show c.holds x' ↔ _ by simp only [Rule.holds,hw,Rule.quad]).mp e'
      | some t =>
        refine .inr ⟨x t,x' t,h.mono (c.small t hw),h'.mono (c.small t hw),?_,?_,l t _⟩
        · exact (show c.holds x ↔ _ by simp only [Rule.holds,hw,Rule.quad]).mp e
        · exact (show c.holds x' ↔ _ by simp only [Rule.holds,hw,Rule.quad]).mp e'
  · let p := W.test k
    change Fit _ _ _ _ _ _ _ (p.quad h.mono) (p.quad h'.mono)
    refine ⟨fun _ _ => l p.l _,fun _ _ => ?_,fun _ _ => l p.u _,fun _ _ => ?_,
      fun _ _ => .inl ⟨rfl,rfl⟩⟩
    · simp only [Probe.quad,add_sub_cancel]; exact l p.r _
    · exact slopes_probe p h.mono h'.mono h.pos h'.pos (p.low h.mono) (h.valid k)
        (p.low h'.mono) (h'.valid k) (fun _ hb e => hb.2 ⟨k,rfl,e.symm⟩)

def Run.image (h : Run W x) (a : J ⊕ K → Scale) : Lab X J K → H := diagram x h.blocks a

lemma read_sign (q : Quad) (a : Scale) (r : ℝ) :
    tri (P r) (q.point a D) (q.point a B) = sgn (r - (q.u + q.h)) := by
  have hb : Up (q.point a B) (q.point a D) (q.u+q.h) := q.span_BD a
  rw [rot,swap,← rot (P r),hb.triP rfl rfl,← sgn_neg,neg_sub]

omit [OrderTop X] in
lemma Run.sign (h : Run W x) (a : J ⊕ K → Scale) (k : K) :
    Signs (h.image a) (bar (W.read k)) (aux (testId J k) D) (aux (testId J k) B) =
      (W.test k).output x := read_sign ((W.test k).quad h.mono) (a (.inr k)) _

end Mnev
