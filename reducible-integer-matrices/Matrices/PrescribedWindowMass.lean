module

public import Matrices.PrescribedWindow
public import Matrices.PrescribedTransfer
public import Matrices.UnitsBorel

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem window_mass_reindex (e : ι ≃ Fin n) (γ : GL ι ℝ) :
    (∫⁻ g,windowTest (n+1) (g.val.submatrix e e * γ.val) ∂realGLHaar (Fin n)) =
      windowMass n := by
  have hm : BorelSpace (Matrix ι ι ℝ) := inferInstanceAs (BorelSpace (ι → ι → ℝ))
  have hu : BorelSpace (GL ι ℝ) :=
    units_borel_of_inducing _ Units.isOpenEmbedding_val.isEmbedding.isInducing
  let f := fun A : Matrix ι ι ℝ => windowTest (n+1) (A * γ.val)
  have hf : Measurable f := (measurable_windowTest _).comp
    (measurable_rect_mul measurable_id measurable_const)
  have hp := realHaar_reindex e.symm
  have he := ((hp.comp (realGL_mass _)).lintegral_comp hf).trans
    ((realGL_mass _).lintegral_comp hf).symm
  refine he.trans ?_
  change (∫⁻ g,windowTest (n+1) (g * γ).val ∂realGLHaar ι) = _
  rw [lintegral_mul_right_eq_self (fun g : GL ι ℝ => windowTest (n+1) g.val)]
  refine (((hp.comp (realGL_mass _)).lintegral_comp
    (measurable_windowTest _)).trans ((realGL_mass _).lintegral_comp
      (measurable_windowTest _)).symm).symm.trans ?_
  exact lintegral_congr fun g => window_reindex _ g.val e

variable {r : ℕ} (m : Fin r → ℕ)

theorem window_parabolic (γ : GL (BlockIndex m) ℝ) :
    blockSphere m * windowMass (∑ i,m i) =
      qrSphereMass (∑ i,m i) * ∫⁻ g,parJac m (diagVal m g) *
        ∫⁻ X,windowTest ((∑ i,m i : ℕ)+1 : ℝ)
          (parPoint m (diagVal m g) X * γ.val) ∂volume ∂diagHaar m := by
  rw [← window_mass_reindex (orderedBlockIndex m) γ]
  refine haar_parabolic_invariant m (f:=fun A => windowTest ((∑ i,m i : ℕ)+1 : ℝ)
    (A * γ.val)) ((measurable_windowTest _).comp
      (measurable_rect_mul measurable_id measurable_const)) ?_
  intro Q hQ A
  rw [Matrix.mul_assoc,window_orth _ _ _ hQ]

end
end Matrices.Prescribed
