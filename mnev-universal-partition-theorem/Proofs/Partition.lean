module

public import Proofs.Statement
public import Proofs.Evaluate
public import Proofs.Rank

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X] [OrderTop X]
variable {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale} {σ : K → Ordering}

def Program.triples (W : Program X J K) := control W.read (testId J)

omit [OrderBot X] [OrderTop X] in
lemma Program.inj (W : Program X J K) : Function.Injective (Function.uncurry W.triples) := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  have hr : Function.Injective W.read := W.disjoint
  fin_cases s <;> fin_cases t <;>
    simp [Function.uncurry,triples,control,bar,aux,hr.eq_iff,testId]

omit [OrderTop X] in
lemma Program.out (W : Program X J K) (l : K) (n : Fin 3) :
    W.triples l n ≠ bar ⊥ ∧ W.triples l n ≠ pole ∧ W.triples l n ≠ tip := by
  have e : W.read l ≠ ⊥ := (bot_le.trans_lt (W.test l).us).ne'
  fin_cases n <;> simp [triples,control,bar,tip,pole,aux,e]

omit [OrderBot X] [OrderTop X] in
lemma Program.stable (W : Program X J K) {i j k : Lab X J K} (e : Unchanged W.triples i j k) :
    Ordinary W.read (testId J) i j k := by
  intro l t
  apply e l
  intro n
  fin_cases n
  · exact t.1
  · exact t.2.2
  · exact t.2.1

lemma Shadow.weight {B J : Type} [LinearOrder B] {n : J → ℕ} {x : B → ℝ} {p : J → H} {L : ℝ} (h : Shadow n x p L) (i : Label B J) : 0 < (plane x p i).w := by
  rcases i with (_|b)|j
  · simp [plane,horiz,I,H.w]
  · change 0 < (P (x b)).w
    simp [P,H.w]; linarith [h.pos b]
  · change 0 < (p j).w
    unfold H.w; linarith [(h.good j).x,(h.good j).y,(h.good j).z]

lemma Run.realizes [Fintype J] [Fintype K] {h : Run W x}
    (d : Shadow level x (liftW h.blocks a) (x ⊤)) :
    Realizes (bar ⊥) pole tip (Signs (h.image a)) (fun i => (h.image a i).pt) := by
  obtain ⟨e,f,g⟩ := h.framed a
  refine ⟨by simp [e,U,P,H.pt,H.w],by simp [f,V,H.pt,H.w],by simp [g,I,H.pt,H.w],?_⟩
  exact fun i j k => tri_pt (d.weight i) (d.weight j) (d.weight k)

omit [LinearOrder X] [OrderBot X] [OrderTop X] in
lemma cal_coord (p : Lab X J K → ℝ × ℝ) (b : X) :
    coordinate (lift ∘ p) b = abscissa (p (bar b)) := by
  change (1 - (p (bar b)).1 - (p (bar b)).2)⁻¹ * (p (bar b)).2 = _
  rw [abscissa,div_eq_inv_mul]

lemma coord_pt (t : ℝ) (ht : 0 ≤ t) : abscissa (P t).pt = t := by
  have w : 0 < (P t).w := by simp [P,H.w]; linarith
  change (lift (P t).pt).z / (lift (P t).pt).x = t
  rw [pt_lift _ w]
  change ((P t).w⁻¹ * t) / ((P t).w⁻¹ * 1) = t
  field_simp

omit [OrderTop X] in
lemma Match.frame {h : Run W x} {χ : Lab X J K → Lab X J K → Lab X J K → Ordering}
    (m : Match W (h.image a) σ χ) : χ (bar ⊥) pole tip = .gt := by
  rw [m.1 _ _ _ (ordinary_pole W _ _),Signs,(h.framed a).1,(h.framed a).2.1,(h.framed a).2.2,x_sign]
  exact pos_iff.mpr (show (0 : ℝ) < 1 by norm_num)

omit [OrderTop X] in
lemma Match.reverse {h : Run W x} {χ : Lab X J K → Lab X J K → Lab X J K → Ordering}
    (m : Match W (h.image a) σ χ) {p : Lab X J K → ℝ × ℝ}
    (g : Realizes (bar ⊥) pole tip χ p) :
    Run W (coordinate (lift ∘ p)) ∧ (∀ k, (W.test k).output (coordinate (lift ∘ p)) = σ k) ∧
      ∀ b : X, 0 < 1 - (p (bar b)).1 - (p (bar b)).2 := by
  have frame : Framed (lift ∘ p) := by
    refine ⟨?_,?_,?_⟩ <;> simp [g.1,g.2.1,g.2.2,lift,U,V,P,I]
  have z : Signs (lift ∘ p) = χ := by
    funext i j k
    simp only [Signs,Function.comp_apply,orient_lift,g.2.2.2]
  have eq : Match W (h.image a) σ (Signs (lift ∘ p)) := z.symm ▸ m
  have hn := normalize frame eq
  refine ⟨hn.execute.1,hn.execute.2,?_⟩
  intro b
  have hh := eq.1 (bar b) pole tip (ordinary_pole W _ _)
  rw [Signs,Signs,frame.2.1,frame.2.2,(h.framed a).2.1,(h.framed a).2.2,x_sign,x_sign] at hh
  exact pos_iff.mp (hh.trans (pos_iff.mpr (show (0 : ℝ) < 1 by norm_num)))

namespace Layout
variable {T N : Type} [Fintype T] [Fintype K] {c : Circuit T N K}
abbrev Space (c : Circuit T N K) := Lab (Mark T K) (Rules c) K

def baseUnit (c : Circuit T N K) : Space c := bar (M start 1)

def readout (c : Circuit T N K) (i : N) : Fin 4 → Space c :=
  ![bar (M (val (c.input i true)) 3), bar (M (val (c.input i true)) 0),
    bar (M (val (c.input i false)) 3),bar (M (val (c.input i false)) 0)]

lemma extraction (p : Space c → ℝ × ℝ) {y : Mark T K → ℝ}
    (e : ∀ b, abscissa (p (bar b)) = y b) (h : y ⊥ = 0) :
    decode (baseUnit c) (readout c) p = c.extract (memory y) := by
  have eq : scale y = y (M start 1) := by
    change y (M start 1) - y ⊥ = _
    rw [h,sub_zero]
  funext i
  simp [decode,baseUnit,readout,e,Circuit.extract,memory,dis,eq]

lemma compiler_tables {f : K → MvPolynomial N ℤ} (C : Compiler c f)
    {x : Mark T K → ℝ} (h : Run (program c) x) (a : Rules c ⊕ K → Scale)
    (d : Drawing level x (liftW h.blocks a) (x ⊤))
    (χ : (K → Ordering) → Space c → Space c → Space c → Ordering)
    (m : ∀ σ, Match (program c) (h.image a) σ (χ σ))
    (loc : ∀ σ, LocalSix (χ σ))
    (full : ∀ σ p, Align (program c).read (testId (Rules c)) (h.image a) σ (fun _ => True) p →
      Signs p = χ σ) :
    Partition f (bar ⊥) pole tip (baseUnit c) (readout c) (program c).triples χ := by
  refine ⟨(program c).inj,(program c).out,fun σ => (m σ).frame,
    fun σ _ _ ij => (m σ).simple d ij,loc,fun σ l => (m σ).2 l,?_,?_,?_⟩
  · intro σ τ i j k e
    have q := (program c).stable e
    rw [(m σ).1 _ _ _ q,(m τ).1 _ _ _ q]
  · intro σ p g
    obtain ⟨r,z,t⟩ := (m σ).reverse g
    have e := extraction p (fun b => (cal_coord p b).symm) r.origin
    have hu : 0 < abscissa (p (baseUnit c)) := by
      rw [baseUnit,← cal_coord,← r.origin]
      exact r.mono (inside start (show (0 : Fin 5) < 1 by decide))
    refine ⟨⟨t _,hu,?_⟩,?_⟩
    · intro i j
      fin_cases j <;> exact t _
    intro k
    rw [e,C.evaluate _ (ok r),← measured r,z]
  intro y
  obtain ⟨x',r,t⟩ := compile C y
  obtain ⟨a',d'⟩ := draw r.blocks r.mono r.pos (fun _ => r.mono.monotone le_top)
  have he : Signs (r.image a') = χ (fun k => sgn (value (f k) y)) := by
    apply full
    refine ⟨frame_agree d'.shadow d.shadow (r.fit h),?_⟩
    intro k _ _ _
    rw [r.sign,measured r,← C.evaluate _ (ok r),t]
  refine ⟨fun i => (r.image a' i).pt,he ▸ (Run.realizes d'.shadow (h := r)),?_⟩
  exact (extraction _ (fun b => coord_pt _ (r.pos b)) r.origin).trans t

end Layout
end Mnev
