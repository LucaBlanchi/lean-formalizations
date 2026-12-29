module

public import Proofs.Semialgebraic

@[expose] public noncomputable section

namespace Mnev
variable {N K E I S : Type} [Fintype N] [Fintype E] [Fintype I]

/-- A single analytic embedding with semialgebraic graph, and rational
inverse coordinates on its image, simultaneously for every sign stratum. -/
def Nash (f : K → MvPolynomial N ℤ) (a b c : E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (I : Type) (_ : Fintype I) (F : Inputs N I → Plane E),
    (∀ x, AnalyticAt ℝ F x) ∧ Topology.IsEmbedding F ∧
    (∀ x, Function.Injective (fderiv ℝ F x)) ∧
    Semi (productSeed N I E) (fun z => F z.1 = z.2) ∧
    (∀ i, Fraction F (fun x => x.1 i)) ∧ (∀ i, Fraction F (fun x => x.2 i)) ∧
    ∀ σ P, Realizes a b c (χ σ) P ↔ ∃ x, F x = P ∧ ∀ k, sgn (value (f k) x.1) = σ k

lemma Poly.analytic {g : Plane E → ℝ} (h : Poly (charts id) g) (p : Plane E) :
    AnalyticAt ℝ g p := by
  induction h with
  | source h =>
    obtain ⟨i,u|u⟩ := h
    · rw [u]
      exact analyticAt_fst.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ × ℝ) i).analyticAt p)
    rw [u]
    exact analyticAt_snd.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ × ℝ) i).analyticAt p)
  | one => exact analyticAt_const
  | add _ _ h g => exact h.add g
  | sub _ _ h g => exact h.sub g
  | mul _ _ h g => exact h.mul g

lemma Fraction.extension {g : S → ℝ} {F : S → Plane E} (h : Fraction F g) :
    ∃ r : Plane E → ℝ, (∀ s, r (F s) = g s) ∧ ∀ s, AnalyticAt ℝ r (F s) := by
  obtain ⟨n,d,a,b,z⟩ := h
  exact ⟨n/d,fun s => (div_eq_iff (z s).1.ne').mpr (z s).2,
    fun s => (a.analytic _).div (b.analytic _) (z s).1.ne'⟩

lemma embedding {F : Inputs N I → Plane E}
    (forward : ∀ x, AnalyticAt ℝ F x)
    (inv : ∀ i, Fraction F (fun x => x.1 i))
    (aux : ∀ i, Fraction F (fun x => x.2 i)) :
    Topology.IsEmbedding F ∧ ∀ x, Function.Injective (fderiv ℝ F x) := by
  choose r u a using fun i => (inv i).extension
  choose t v b using fun i => (aux i).extension
  let G (p : Plane E) : Inputs N I := (fun i => r i p,fun i => t i p)
  have left : Function.LeftInverse G F := fun x => Prod.ext (funext fun i => u i x)
    (funext fun i => v i x)
  have invAn (x : Inputs N I) : AnalyticAt ℝ G (F x) :=
    (AnalyticAt.pi (fun i => a i x)).prod (AnalyticAt.pi (fun i => b i x))
  constructor
  · have c : Continuous (G ∘ (Subtype.val : Set.range F → Plane E)) := by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨_,x,rfl⟩
      exact ContinuousAt.comp (f := Subtype.val) (g := G) (invAn x).continuousAt continuousAt_subtype_val
    have l : Function.LeftInverse (G ∘ Subtype.val) (Set.rangeFactorization F) := left
    have cf := continuous_iff_continuousAt.mpr (fun x => (forward x).continuousAt)
    exact Topology.IsEmbedding.subtypeVal.comp (l.isEmbedding c cf.rangeFactorization)
  intro x
  have eq := (invAn x).hasStrictFDerivAt.hasFDerivAt.comp x
    (forward x).hasStrictFDerivAt.hasFDerivAt
  have dg : fderiv ℝ G (F x) ∘L fderiv ℝ F x = ContinuousLinearMap.id ℝ _ :=
    eq.unique (left.id.symm ▸ hasFDerivAt_id x)
  exact Function.LeftInverse.injective (g := fderiv ℝ G (F x)) (fun v => DFunLike.congr_fun dg v)

lemma Stable.nash [Finite K] {f : K → MvPolynomial N ℤ} {a b c u : E} {r : N → Fin 4 → E}
    {χ : (K → Ordering) → E → E → E → Ordering}
    (s : Stable f a b c u r χ) : Nash f a b c χ := by
  classical
  obtain ⟨T,p,base,B,hb,parts,_,adds,fwd,bwd⟩ := s
  obtain ⟨J,_,q,h⟩ := adds.rectify
  let := Fintype.ofFinite J
  have onto (x : Inputs N J) : ∃ t, base t = x.1 ∧ q t = x.2 := by
    obtain ⟨v,e⟩ := hb x.1
    obtain ⟨t,z,w⟩ := h.onto v x.2
    exact ⟨t,(funext fun i => (z _ ⟨i,rfl⟩).symm).trans e,w⟩
  choose point bp qp using onto
  let F : Inputs N J → Plane E := p ∘ point
  have both (σ : K → Ordering) (P : Plane E) :
      Realizes a b c (χ σ) P ↔ ∃ x, F x = P ∧ ∀ k, sgn (value (f k) x.1) = σ k := by
    rw [parts]
    constructor
    · rintro ⟨t,rfl,sg⟩
      let x : Inputs N J := (base t,q t)
      have ag : agree (family base) (point x) t := by
        rintro _ ⟨i,rfl⟩
        exact congrFun (bp x) i
      have e := h.unique _ _ ag (qp x)
      refine ⟨x,?_,sg⟩
      funext i
      exact Prod.ext ((fwd _ ⟨i,.inl rfl⟩).equal e) ((fwd _ ⟨i,.inr rfl⟩).equal e)
    rintro ⟨x,rfl,sg⟩
    exact ⟨point x,rfl,by rw [bp]; exact sg⟩
  have image (P) : (∃ σ, Realizes a b c (χ σ) P) ↔ ∃ x, F x = P := by
    simp only [both]
    constructor
    · rintro ⟨σ,x,e,_⟩; exact ⟨x,e⟩
    rintro ⟨x,e⟩
    exact ⟨fun k => sgn (value (f k) x.1),x,e,fun _ => rfl⟩
  have back (g : T → ℝ) (h₁ : Rat B g) : Rat (charts F) (fun x => g (point x)) := by
    apply (h₁.change bwd).map
    rintro _ ⟨i,t|t⟩
    · exact .source ⟨i,.inl (by rw [t]; rfl)⟩
    exact .source ⟨i,.inr (by rw [t]; rfl)⟩
  have first (i) : Fraction F (fun x => x.1 i) :=
    ((back (fun s => base s i) (.source (h.subset _ ⟨i,rfl⟩))).congr
      (fun x => congrFun (bp x) i)).fraction
  have second (i) : Fraction F (fun x => x.2 i) :=
    ((back _ (h.rat i)).congr (fun x => congrFun (qp x) i)).fraction
  have smooth (x : Inputs N J) : AnalyticAt ℝ F x := by
    have p₁ : RegularOn (family base) point x := by
      rintro _ ⟨i,rfl⟩
      simp only [bp]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N => ℝ) i).analyticAt _ |>.comp analyticAt_fst
    have p₂ (i : J) : AnalyticAt ℝ (fun y => q (point y) i) x := by
      simp only [qp]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) i).analyticAt _ |>.comp analyticAt_snd
    have z := h.smooth point x p₁ p₂
    exact AnalyticAt.pi (f := fun i y => p (point y) i) (fun i =>
      ((fwd _ ⟨i,.inl rfl⟩).regular z).prod ((fwd _ ⟨i,.inr rfl⟩).regular z))
  obtain ⟨t,v⟩ := embedding smooth first second
  exact ⟨J,_,F,smooth,t,v,graph image first second,first,second,both⟩

end Mnev
