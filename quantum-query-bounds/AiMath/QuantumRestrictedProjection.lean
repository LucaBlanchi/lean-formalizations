module

public import AiMath.QuantumRestrictedFinite
public import AiMath.QuantumMatrixProjection

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators InnerProductSpace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def restrictedProjectionColumn (R : Matrix (ι) (ι) ℝ)
    (γ : ℝ) (j : ι) : EuclideanSpace ℝ (ι) :=
  WithLp.toLp 2 (fun i => R i j / Real.sqrt γ)

theorem restricted_projection_column_unit (R : Matrix (ι) (ι) ℝ)
    (hRt : R.transpose = R) (hR : R*R=R) {γ : ℝ} (hγ : 0<γ)
    (hdiag : ∀j,R j j=γ) (j : ι) : ‖restrictedProjectionColumn R γ j‖=1 := by
  have hs : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hnorm : ‖restrictedProjectionColumn R γ j‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [restrictedProjectionColumn,Real.norm_eq_abs,sq_abs,div_pow,
      ← Finset.sum_div,projection_column_square_sum R hRt hR j,hdiag j,hs,div_self hγ.ne']
  nlinarith [norm_nonneg (restrictedProjectionColumn R γ j)]

theorem restricted_projection_bessel (R : Matrix (ι) (ι) ℝ)
    (hRt : R.transpose=R) (hR : R*R=R) {γ : ℝ} (hγ : 0<γ)
    (x : EuclideanSpace ℝ (ι)) :
    ∑j, ‖⟪x,restrictedProjectionColumn R γ j⟫_ℝ‖^2 ≤ (1/γ)*‖x‖^2 := by
  have hcoord : ∀j, ⟪x,restrictedProjectionColumn R γ j⟫_ℝ=(R*ᵥ x) j / Real.sqrt γ := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [restrictedProjectionColumn,star_trivial,dotProduct,
      ← Finset.sum_div,Matrix.mulVec]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have ht := congrArg (fun M : Matrix (ι) (ι) ℝ => M j i) hRt
    simp only [Matrix.transpose_apply] at ht
    rw [ht]
    ring
  simp_rw [hcoord,Real.norm_eq_abs,sq_abs,div_pow]
  rw [← Finset.sum_div,Real.sq_sqrt hγ.le]
  have hc := projection_square_sum_le R hRt hR (fun i => x i)
  have hn : ‖x‖^2=∑i,(x i)^2 := by simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq x
  rw [hn]
  exact (div_le_div_of_nonneg_right hc hγ.le).trans_eq (by ring)

/-- Sharp restricted invertibility for actual constant-diagonal orthogonal projections.
The returned vectors are the original, unnormalized projection columns. -/
theorem restricted_projection_subset (hd : 1≤Fintype.card ι)
    (R : Matrix (ι) (ι) ℝ) (hRt : R.transpose=R) (hR : R*R=R)
    {γ : ℝ} (hγ : 0<γ) (hdiag : ∀j,R j j=γ) :
    ∃σ : Finset (ι), ⌊(Fintype.card ι:ℝ)*γ/4⌋₊ ≤ σ.card ∧
      ∀a : ι→ℝ, (γ/4)*(∑j∈σ,(a j)^2) ≤
        ∑i, (∑j∈σ,a j*R i j)^2 := by
  obtain ⟨σ,hcard,hriesz⟩ := restricted_sharp_bessel_fintype hd
    (restricted_projection_column_unit R hRt hR hγ hdiag)
    (show 0<(1/γ:ℝ) by positivity)
    (restricted_projection_bessel R hRt hR hγ)
  have heq : (Fintype.card ι:ℝ)/(4*(1/γ))=(Fintype.card ι:ℝ)*γ/4 := by field_simp
  refine ⟨σ,by simpa only [heq] using hcard,fun a => ?_⟩
  have hn := hriesz a
  have hnorm : ‖∑j∈σ,a j • restrictedProjectionColumn R γ j‖^2 =
      (∑i, (∑j∈σ,a j*R i j)^2)/γ := by
    rw [EuclideanSpace.norm_sq_eq]
    have heval : ∀i, (∑j∈σ,a j • restrictedProjectionColumn R γ j) i =
        (∑j∈σ,a j*R i j)/Real.sqrt γ := by
      intro i
      simp [restrictedProjectionColumn,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_div,mul_div_assoc]
    simp_rw [heval,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hγ.le]
    rw [← Finset.sum_div]
  rw [hnorm] at hn
  simp only [Real.norm_eq_abs,sq_abs] at hn
  have hh := (le_div_iff₀ hγ).mp hn
  nlinarith

/-- The selected principal compression has lower bound γ/4, expressed on
vectors supported on the selected coordinates. -/
theorem restricted_projection_principal (hd : 1≤Fintype.card ι)
    (R : Matrix ι ι ℝ) (hRt : R.transpose=R) (hR : R*R=R)
    {γ : ℝ} (hγ : 0<γ) (hdiag : ∀j,R j j=γ) :
    ∃σ : Finset ι, ⌊(Fintype.card ι:ℝ)*γ/4⌋₊≤σ.card ∧
      ∀a:ι→ℝ, (∀i∉σ,a i=0) → (γ/4)*(∑i,(a i)^2)≤dotProduct a (R*ᵥa) := by
  obtain ⟨σ,hcard,hr⟩ := restricted_projection_subset hd R hRt hR hγ hdiag
  refine ⟨σ,hcard,fun a ha => ?_⟩
  have hsuma : (∑j∈σ,(a j)^2)=∑j,(a j)^2 :=
    Finset.sum_subset (Finset.subset_univ σ) (fun j _ hj => by rw [ha j hj]; norm_num)
  have hsumR : ∀i,(∑j∈σ,a j*R i j)=(R*ᵥa) i := by
    intro i
    rw [Matrix.mulVec,dotProduct]
    calc
      _ = ∑j,a j*R i j :=
        Finset.sum_subset (Finset.subset_univ σ) (fun j _ hj => by rw [ha j hj]; norm_num)
      _ = _ := Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdot : dotProduct (R*ᵥa) (R*ᵥa)=dotProduct a (R*ᵥa) := by
    rw [← Matrix.dotProduct_transpose_mulVec R a (R*ᵥa),hRt,Matrix.mulVec_mulVec,hR]
  have hn := hr a
  simp_rw [hsumR] at hn
  rw [hsuma] at hn
  simpa only [dotProduct,pow_two] using hn.trans_eq (by simpa only [dotProduct,pow_two] using hdot)

#print axioms restricted_projection_principal
end AiMath.Quantum
