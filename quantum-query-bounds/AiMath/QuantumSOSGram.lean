module

public import AiMath.QuantumSOSCone
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! Gram-matrix support facts for the actual SOS cone in §3. -/
namespace AiMath.Quantum
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive Gram matrix supported by P has a factor whose columns are
also supported by P. This is a genuine factorization, not a square-root
assumption supplied by the caller. -/
theorem supported_psd_factor (P K : Matrix ι ι ℝ)
    (hPt : P.transpose = P) (hP : P*P=P)
    (hK : K.PosSemidef) (hsupport : P*K*P=K) :
    ∃ W : Matrix ι ι ℝ, K=W*W.transpose ∧ P*W=W := by
  obtain ⟨a,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  let W := a.conjTranspose
  have hWW : K=W*W.conjTranspose := by
    simpa [W,Matrix.star_eq_conjTranspose] using ha
  have hPK : P*K=K := by
    calc
      P*K = P*(P*K*P) := by rw [hsupport]
      _ = (P*P)*K*P := by noncomm_ring
      _ = K := by rw [hP,hsupport]
  have hzero : (1-P)*K=0 := by rw [sub_mul,one_mul,hPK,sub_self]
  have hPt' : P.conjTranspose=P := by simpa using hPt
  have hgram : ((1-P)*W)*((1-P)*W).conjTranspose=0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one,hPt']
    calc
      (1-P)*W*(W.conjTranspose*(1-P)) = (1-P)*(W*W.conjTranspose)*(1-P) := by noncomm_ring
      _ = (1-P)*K*(1-P) := by rw [← hWW]
      _ = 0 := by rw [hzero,zero_mul]
  have hm : (1-P)*W=0 := Matrix.self_mul_conjTranspose_eq_zero.mp hgram
  have hPW : P*W=W := by
    rw [sub_mul,one_mul] at hm
    exact (sub_eq_zero.mp hm).symm
  exact ⟨W,by simpa using hWW,hPW⟩

/-- The Fin-index definition of SOS also accepts any finite family of squares. -/
theorem isSOS_of_finite_family {κ : Type*} [Fintype κ]
    (V : Submodule ℝ (ι → ℝ)) (v : κ → ι → ℝ) (hv : ∀ j, v j ∈ V) :
    isSOS V (fun i => ∑ j, (v j i)^2) := by
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun j => v (e.symm j), fun j => hv _, ?_⟩
  intro i
  exact Fintype.sum_equiv e (fun j => (v j i)^2)
    (fun j => (v (e.symm j) i)^2) (fun j => by simp)

/-- The actual sums-of-squares cone equals diagonals of PSD matrices supported
by P, including the factorization and support implication in both directions. -/
theorem isSOS_range_iff_supported_gram (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P) (p : ι → ℝ) :
    isSOS (LinearMap.range P.mulVecLin) p ↔
    ∃ K : Matrix ι ι ℝ, K.PosSemidef ∧ P*K*P=K ∧ ∀ i, K i i=p i := by
  constructor
  · intro ⟨m,v,hv,hp⟩
    let W : Matrix ι (Fin m) ℝ := fun i j => v j i
    have hPW : P*W=W := by
      ext i j
      have hx : P *ᵥ v j = v j := by
        obtain ⟨x,hx⟩ := hv j
        change P *ᵥ x=v j at hx
        rw [← hx,Matrix.mulVec_mulVec,hP]
      exact congrFun hx i
    refine ⟨W*W.transpose, ?_, ?_, ?_⟩
    · simpa using Matrix.posSemidef_self_mul_conjTranspose W
    · have hWP : W.transpose*P=W.transpose := by
        have ht := congrArg Matrix.transpose hPW
        simpa [Matrix.transpose_mul,hPt] using ht
      calc
        P*(W*W.transpose)*P = (P*W)*(W.transpose*P) := by simp only [Matrix.mul_assoc]
        _ = W*W.transpose := by rw [hPW,hWP]
    · intro i
      change (∑ j, W i j*W i j)=p i
      rw [hp i]
      simp only [W,pow_two]
  · intro ⟨K,hK,hs,hd⟩
    obtain ⟨W,hWW,hPW⟩ := supported_psd_factor P K hPt hP hK hs
    have hv (j : ι) : (fun i => W i j) ∈ LinearMap.range P.mulVecLin := by
      refine ⟨fun i => W i j, ?_⟩
      ext i
      change (P*W) i j=W i j
      rw [hPW]
    have hp : p=(fun i => ∑ j, (W i j)^2) := by
      funext i
      rw [← hd i,hWW]
      simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
    rw [hp]
    exact isSOS_of_finite_family _ (fun j i => W i j) hv

#print axioms supported_psd_factor
#print axioms isSOS_range_iff_supported_gram
end AiMath.Quantum
