module

public import Matrices.PrescribedParabolicQR
public import Matrices.BalancedChartQR

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

def diagVal (g : DiagGroup m) : FlagDiagonal m ℝ := fun i => (g i).val

theorem parJac_orth (Q : FlagDiagonal m ℝ) (hQ : ∀ i,(Q i)ᵀ * Q i = 1)
    (R : FlagDiagonal m ℝ) :
    parJac m (fun i => Q i * R i) = parJac m R := by
  have hd (i) : |(Q i).det| = 1 := by
    have hh := congrArg Matrix.det (hQ i)
    rw [det_mul,det_transpose,det_one] at hh
    rw [← Real.sqrt_sq_eq_abs,sq,hh,Real.sqrt_one]
  unfold parJac flagCrossDensity
  simp only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,det_mul,abs_inv,abs_mul,hd,one_mul]

theorem haar_parabolic_invariant {f : Matrix (BlockIndex m) (BlockIndex m) ℝ → ℝ≥0∞}
    (hf : Measurable f) (hi : ∀ Q : Matrix (BlockIndex m) (BlockIndex m) ℝ,
      Qᵀ * Q = 1 → ∀ A,f (Q * A) = f A) :
    blockSphere m * (∫⁻ g,f (g.val.submatrix (orderedBlockIndex m) (orderedBlockIndex m))
      ∂realGLHaar (Fin (∑ i,m i))) =
      qrSphereMass (∑ i,m i) * ∫⁻ g,parJac m (diagVal m g) *
        ∫⁻ X,f (parPoint m (diagVal m g) X) ∂volume ∂diagHaar m := by
  refine Eq.trans ?_ ((haar_parabolic m hf).trans ?_)
  · congr 1
    apply lintegral_congr
    intro g
    obtain ⟨Q,hQ,h⟩ := unit_qr_decomp _ g.isUnit
    let e := orderedBlockIndex m
    have he : (Q.submatrix e e)ᵀ * Q.submatrix e e = 1 := by
      change Qᵀ.submatrix e e * Q.submatrix e e = 1
      rw [submatrix_mul_equiv,hQ,submatrix_one_equiv]
    rw [h,← submatrix_mul_equiv _ _ _ e,hi _ he]
    rfl
  congr 1
  apply lintegral_congr
  intro g
  choose Q hQ h using fun i => unit_qr_decomp _ (g i).isUnit
  have hd : diagVal m g = fun i => Q i * diagTrig m g i := funext h
  have ht : (blockDiagonal' Q)ᵀ * blockDiagonal' Q = 1 := by
    rw [blockDiagonal'_transpose,← blockDiagonal'_mul]
    simp only [hQ]
    exact blockDiagonal'_one
  rw [hd,parJac_orth m Q hQ]
  congr 1
  apply lintegral_congr
  intro X
  rw [parPoint,parPoint,blockDiagonal'_mul,Matrix.mul_assoc,hi _ ht]

end
end Matrices.Prescribed
