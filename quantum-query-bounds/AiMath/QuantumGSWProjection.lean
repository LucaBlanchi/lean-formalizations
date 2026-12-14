module

public import AiMath.QuantumGSWFinite
public import AiMath.QuantumSOSEnergy

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ENNReal RealInnerProductSpace
open Matrix MeasureTheory ProbabilityTheory
open BackgroundGSW
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem projection_column_square_sum (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hR : R*R=R) (i : ι) : ∑ k,(R k i)^2=R i i := by
  have h := congrFun (congrFun hR i) i
  have hs : ∀ k,R i k=R k i := fun k => congrFun (congrFun hRt k) i
  simpa only [Matrix.mul_apply,hs,pow_two] using h

noncomputable def signingMatrix (R : Matrix ι ι ℝ) (A : ι → Prop)
    [DecidablePred A] (g : ℝ) : Matrix ι ι ℝ :=
  R*Matrix.diagonal (fun i => if A i then (Real.sqrt g)⁻¹ else 0)

 theorem signingMatrix_entry (R : Matrix ι ι ℝ) (A : ι → Prop)
    [DecidablePred A] (g : ℝ) (i j : ι) :
    signingMatrix R A g i j=if A j then R i j/Real.sqrt g else 0 := by
  simp [signingMatrix,div_eq_mul_inv]

 theorem signingMatrix_projection (R : Matrix ι ι ℝ) (hR : R*R=R)
    (A : ι → Prop) [DecidablePred A] (g : ℝ) :
    R*signingMatrix R A g=signingMatrix R A g := by
  rw [signingMatrix,← Matrix.mul_assoc,hR]

 theorem signingMatrix_column_norm (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hR : R*R=R)
    (g : ℝ) (hg : 0<g) (hd : ∀i,R i i=g)
    (A : ι → Prop) [DecidablePred A] (j : ι) :
    ‖gswCol (signingMatrix R A g) j‖^2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [gswCol_apply,signingMatrix_entry]
  by_cases ha : A j
  · simp only [ha,ite_true,div_pow,← Finset.sum_div]
    rw [projection_column_square_sum R hRt hR j,hd,Real.sq_sqrt hg.le,div_self hg.ne']
  · simp [ha]

 theorem signingMatrix_test (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hR : R*R=R)
    (A : ι → Prop) [DecidablePred A] (g : ℝ) (x : ι → ℝ) (i : ι) :
    ⟪(WithLp.toLp 2 (fun k => R k i) : EuclideanSpace ℝ ι),
      WithLp.toLp 2 (signingMatrix R A g *ᵥ x)⟫=
        (signingMatrix R A g *ᵥ x) i := by
  have hs : (fun k => R k i)=(fun k => R i k) := by
    funext k
    exact congrFun (congrFun hRt i) k
  have heq : ⟪(WithLp.toLp 2 (fun k => R k i) : EuclideanSpace ℝ ι),
      WithLp.toLp 2 (signingMatrix R A g *ᵥ x)⟫=
      (fun k => R k i) ⬝ᵥ (signingMatrix R A g *ᵥ x) := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  rw [heq,hs]
  rw [Matrix.dotProduct_mulVec]
  have he : (fun k => R i k) ᵥ* signingMatrix R A g=
      fun k => signingMatrix R A g i k := by
    funext j
    exact congrFun (congrFun (signingMatrix_projection R hR A g) i) j
  rw [he]
  rfl

/-- Actual finite signing law on any selected coordinate set. Its residual
second moment is bounded at every coordinate, not only on the selected set. -/
theorem projection_signing_distribution (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hR : R*R=R)
    (g : ℝ) (hg : 0<g) (hd : ∀i,R i i=g)
    (A : ι → Prop) [DecidablePred A] :
    ∃ (w : (ι → Bool) → ℝ) (z : (ι → Bool) → ι → ℝ),
      (∀ b,0≤w b) ∧ (∑ b,w b)=1 ∧
      (∀ b i,A i → z b i=1 ∨ z b i= -1) ∧
      (∀ b i,¬A i → z b i=0) ∧
      ∀ i,weightedMean w (fun b => ((R *ᵥ z b) i)^2)≤g^2 := by
  classical
  let B := signingMatrix R A g
  let hz : ∀ i : ι, |(0 : ι → ℝ) i|≤1 := fun _ => by norm_num
  let p := gswPMF B 0 hz
  have hp : ∀ x ∈ p.support,IsRademacherVec x := fun _ hx => gswPMF_mem_rademacher B 0 hz hx
  let w : (ι → Bool) → ℝ := fun b => (p (finiteSigning b)).toReal
  let z : (ι → Bool) → ι → ℝ := fun b i => if A i then finiteSigning b i else 0
  refine ⟨w,z,fun _ => ENNReal.toReal_nonneg,signPMF_real_sum p hp,?_,?_,?_⟩
  · intro b i hi
    simp only [z,hi,ite_true,finiteSigning]
    cases b i <;> simp
  · intro b i hi
    simp [z,hi]
  · intro i
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k => R k i)
    have hy : ‖y‖^2=g := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (projection_column_square_sum R hRt hR i).trans (hd i)
    have hbound := gswPMF_quadForm_le_norm_sq B 0 hz (by norm_num : (0:ℝ)≤1)
      (signingMatrix_column_norm R hRt hR g hg hd A) y
    have hfun : (fun x : ι → ℝ =>
        ⟪y,WithLp.toLp 2 (B *ᵥ (x-0))⟫^2)=fun x => ((B *ᵥ x) i)^2 := by
      funext x
      simp only [sub_zero]
      rw [signingMatrix_test R hRt hR A g x i]
    rw [hfun,hy,one_mul] at hbound
    have hc : Continuous (fun x : ι → ℝ => ((B *ᵥ x) i)^2) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    rw [gswMeasure,signPMF_integral p hp _ (signPMF_integrable p hp _ hc)] at hbound
    have hres : ∀ b,(R *ᵥ z b) i=Real.sqrt g*((B *ᵥ finiteSigning b) i) := by
      intro b
      simp only [Matrix.mulVec,dotProduct,B,signingMatrix_entry,Finset.mul_sum,z]
      apply Finset.sum_congr rfl
      intro j _
      by_cases ha : A j
      · simp only [ha,ite_true]
        field_simp
      · simp [ha]
    simp_rw [hres,mul_pow,Real.sq_sqrt hg.le]
    unfold weightedMean
    have he : (∑ b,w b*(g*((B *ᵥ finiteSigning b) i)^2))=
        g*(∑ b,w b*((B *ᵥ finiteSigning b) i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hbound hg.le).trans_eq (pow_two g).symm

#print axioms projection_signing_distribution
#print axioms signingMatrix_test
end AiMath.Quantum
