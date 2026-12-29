module

public import Proofs.Recover

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X] [OrderTop X]
variable {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale} {σ : K → Ordering}

lemma Quad.mono (q : Quad) (a : Scale) : Function.Injective (q.point a) := by
  have ab := (q.span_AB a).2.ne
  have ac := (q.span_AC a).1.ne
  have ad := (q.span_AD a).1.ne
  have bc := (q.span_BC a).1.ne
  have bd := (q.span_BD a).1.ne
  have cd : q.point a C ≠ q.point a D := by
    intro e
    have h := q.acd a
    rw [e,rot,dup] at h; contradiction
  intro i j e
  have ex := congrArg H.x e
  have ez := congrArg H.z e
  cases i <;> cases j <;> first | rfl | contradiction | exact (ab ez.symm).elim | exact (ac ex.symm).elim | exact (ad ex.symm).elim | exact (bc ex.symm).elim | exact (bd ex.symm).elim | exact (cd e.symm).elim

variable [Fintype J] [Fintype K]

omit [OrderBot X] [OrderTop X] in
lemma Drawing.inj {q : J → Quad} {s : J → Scale} {L : ℝ} (d : Drawing level x (liftW q s) L) :
    Function.Injective (liftW q s) := by
  intro i j e
  have aux {i j : Wing J} (e : liftW q s i = liftW q s j) (l : level i < level j) : False := by
    have f := (d.sep i j l).high
    rw [e] at f
    linarith [(d.good j).z]
  have r : level i = level j := by
    rcases lt_trichotomy (level i) (level j) with l|l|l
    · exact (aux e l).elim
    · exact l
    exact (aux e.symm l).elim
  rcases i with _|⟨u,b⟩ <;> rcases j with _|⟨v,c⟩
  · rfl
  · exact ((height_lt v).ne' r).elim
  · exact ((height_lt u).ne r).elim
  obtain rfl := height_inj (show height u = height v from r)
  obtain rfl := (q u).mono (s u) e
  rfl

lemma Run.simple {h : Run W x} (d : Drawing level x (liftW h.blocks a) (x ⊤))
    {i j : Lab X J K} (ij : i ≠ j) :
    Signs (h.image a) i j (bar ⊥) ≠ .eq ∨ Signs (h.image a) i j pole ≠ .eq ∨
      Signs (h.image a) i j tip ≠ .eq := by
  by_contra! e
  obtain ⟨e₁,e₂,e₃⟩ := e
  simp only [Signs,(h.framed a).1,(h.framed a).2.1,(h.framed a).2.2,tri,zero_iff] at e₁ e₂ e₃
  rcases i with (_|b)|u <;> rcases j with (_|c)|v <;>
    simp only [Run.image,diagram,plane,Sum.elim_inl,Sum.elim_inr,horiz,det,P,U,I,V,
      (d.good _).y] at e₁ e₂ e₃
  · exact ij rfl
  · linarith
  · linarith
  · linarith
  · exact ij (by rw [h.mono.injective (show x b = x c by linarith)])
  · linarith
  · linarith
  · linarith
  apply ij
  congr 1
  apply d.inj
  have he : ∀ a b : H, a.x = b.x → a.y = b.y → a.z = b.z → a = b := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto
  exact he _ _ (by linarith) ((d.good u).y.trans (d.good v).y.symm) (by linarith)

omit [OrderTop X] [Fintype J] [Fintype K] in
lemma ordinary_bottom (W : Program X J K) (j k : Lab X J K) :
    Ordinary W.read (testId J) j k (bar ⊥) := by
  intro i
  have e : W.read i ≠ ⊥ := (bot_le.trans_lt (W.test i).us).ne'
  simp only [Has,bar,aux,reduceCtorEq,or_false,Sum.inl.injEq,Option.some.injEq,e]
  rintro ⟨rfl|rfl,h,g⟩ <;> simp at h g <;> subst_vars <;> simp_all

lemma Match.simple {h : Run W x} (d : Drawing level x (liftW h.blocks a) (x ⊤))
    {χ : Lab X J K → Lab X J K → Lab X J K → Ordering} (m : Match W (h.image a) σ χ)
    {i j : Lab X J K} (ij : i ≠ j) :
    χ i j (bar ⊥) ≠ .eq ∨ χ i j pole ≠ .eq ∨ χ i j tip ≠ .eq := by
  rw [m.1 _ _ _ (ordinary_bottom W _ _),m.1 _ _ _ (ordinary_pole W _ _).rot.rot,
    m.1 _ _ _ (ordinary_tip W _ _)]
  exact Run.simple d ij

end Mnev
