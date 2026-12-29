module

public import Proofs.Local

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X]
variable {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale} {σ : K → Ordering}

abbrev U : H := P 0

def Framed (p : Lab X J K → H) := p (bar ⊥) = U ∧ p pole = V ∧ p tip = I

lemma Run.framed (h : Run W x) (a : J ⊕ K → Scale) : Framed (h.image a) := by
  refine ⟨?_,rfl,rfl⟩
  change P (x ⊥) = P 0
  rw [h.origin]

omit [OrderBot X] in
lemma ordinary_pole (W : Program X J K) (j k : Lab X J K) :
    Ordinary W.read (testId J) j pole k := by
  intro i
  simp only [Has,bar,pole,aux,reduceCtorEq,false_or]
  rintro ⟨rfl|rfl,h,g⟩ <;> simp at h g <;> subst_vars <;> simp_all

omit [OrderBot X] in
lemma ordinary_tip (W : Program X J K) (j k : Lab X J K) :
    Ordinary W.read (testId J) j k tip := by
  intro i
  simp only [Has,bar,tip,aux,reduceCtorEq,or_false,Sum.inl.injEq]
  rintro ⟨rfl|rfl,h,g⟩ <;> simp at h g <;> subst_vars <;> simp_all

omit [OrderBot X] in
lemma ordinary_off (W : Program X J K) (u v w : Wing (J ⊕ K)) :
    Ordinary W.read (testId J) (.inr u) (.inr v) (.inr w) := by
  intro i; simp [Has,bar]

omit [OrderBot X] in
lemma ordinary_mixed (W : Program X J K) (u : X) (j : J ⊕ K) (s t : Side)
    (e : ¬Forbidden s t ∨ ∀ k, j ≠ testId J k ∨ u ≠ W.read k) :
    Ordinary W.read (testId J) (bar u) (aux j s) (aux j t) := by
  intro k
  simp only [Has,bar,aux,Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq,Prod.mk.injEq,reduceCtorEq,
    false_or,or_false]
  rcases e with e|e
  · intro h
    apply e
    unfold Forbidden
    rcases h with ⟨_,⟨_,el⟩|⟨_,el⟩,⟨_,er⟩|⟨_,er⟩⟩ <;> subst_vars <;> simp_all
  rcases e k with e|e <;> simp [Ne.symm e]

def normalizer (p : Lab X J K → H) : Lab X J K → ℝ
  | .inl none => 1
  | .inl (some b) => (p (bar b)).x⁻¹
  | .inr w => (p (.inr w)).y⁻¹

def calibrated (p : Lab X J K → H) (i : Lab X J K) := scl (normalizer p i) (p i)

def coordinate (p : Lab X J K → H) (b : X) := (calibrated p (bar b)).z

lemma x_sign (r : H) : tri r V I = sgn r.x := by simp [V,I,tri,det]

lemma y_sign (r : H) : tri U r I = sgn r.y := by simp [U,P,I,tri,det]

variable {p : Lab X J K → H} {h : Run W x}

structure Normal (h : Run W x) (a : J ⊕ K → Scale) (σ : K → Ordering)
    (p : Lab X J K → H) : Prop where
  matchSigns : Match W (h.image a) σ (Signs (calibrated p))
  bar : ∀ b, calibrated p (Mnev.bar b) = P (coordinate p b)
  mono : StrictMono (coordinate p)
  origin : coordinate p ⊥ = 0
  tip : calibrated p Mnev.tip = I
  pole : calibrated p Mnev.pole = V
  y : ∀ w, (calibrated p (.inr w)).y = 1

lemma normalize (e : Framed p) (φ : Match W (h.image a) σ (Signs p)) : Normal h a σ p := by
  have eh := h.framed a
  have xp (j) : sgn (p j).x = sgn (h.image a j).x := by
    have := φ.1 j pole tip (ordinary_pole W _ _)
    rwa [Signs,Signs,e.2.1,e.2.2,eh.2.1,eh.2.2,x_sign,x_sign] at this
  have yp (j) : sgn (p j).y = sgn (h.image a j).y := by
    have := φ.1 (bar ⊥) j tip (ordinary_tip W _ _)
    rwa [Signs,Signs,e.1,e.2.2,eh.1,eh.2.2,y_sign,y_sign] at this
  have xb (b : X) : 0 < (p (bar b)).x := by
    rw [← pos_iff,xp]
    exact pos_iff.mpr (show (0 : ℝ) < 1 by norm_num)
  have yb (b : X) : (p (bar b)).y = 0 := by
    rw [← zero_iff,yp]
    exact sgn_zero
  have yw (w) : 0 < (p (.inr w)).y := by
    rw [← pos_iff,yp]
    rcases w with _|⟨i,s⟩ <;> exact pos_iff.mpr (show (0 : ℝ) < 1 by norm_num)
  have np (i : Lab X J K) : 0 < normalizer p i := by
    rcases i with (_|b)|w
    · exact one_pos
    · exact inv_pos.mpr (xb b)
    · exact inv_pos.mpr (yw w)
  have equiv : Signs (calibrated p) = Signs p := by
    funext i j k
    exact tri_scale (np i) (np j) (np k) _ _ _
  have f : Match W (h.image a) σ (Signs (calibrated p)) := equiv.symm ▸ φ
  have cb (b) : calibrated p (bar b) = P (coordinate p b) := by
    change scl (p (bar b)).x⁻¹ (p (bar b)) = _
    simp only [scl,P,H.mk.injEq,inv_mul_cancel₀ (xb b).ne',yb,mul_zero,true_and]
    rfl
  have cv : calibrated p pole = V := by
    change scl (p pole).y⁻¹ (p pole) = _
    simp [e.2.1,scl,V]
  refine ⟨f,cb,?_,?_,?_,cv,?_⟩
  · intro i j ij
    have g := f.1 (bar i) pole (bar j) (ordinary_pole W _ _)
    change tri _ _ _ = tri (P (x i)) V (P (x j)) at g
    rw [cb,cv,cb,angle_base rfl,angle_base rfl] at g
    exact sub_pos.mp (pos_iff.mp (g.trans (pos_iff.mpr (sub_pos.mpr (h.mono ij)))))
  · change (scl (p (bar ⊥)).x⁻¹ (p (bar ⊥))).z = 0
    simp [e.1,scl,U,P]
  · change scl 1 (p tip) = _
    simp [e.2.2,scl,I]
  intro w
  exact inv_mul_cancel₀ (yw w).ne'

end Mnev
