module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section


/-! Isometries of the remaining QR space extend by the identity on the chosen directions. -/
namespace Matrices
open Submodule Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable (P : Submodule ℝ E) [P.HasOrthogonalProjection] (e : Pᗮ ≃ₗᵢ[ℝ] Pᗮ)

noncomputable def extendComplement : E ≃ₗᵢ[ℝ] E :=
  P.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ P) e).trans
      P.orthogonalDecomposition.symm)

theorem extendComplement_add (p : P) (w : Pᗮ) :
    extendComplement P e ((p : E) + (w : E)) = (p : E) + (e w : E) := by
  change extendComplement P e (P.orthogonalDecomposition.symm (WithLp.toLp 2 (p,w))) = _
  unfold extendComplement
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem extendComplement_fixed (p : P) : extendComplement P e p = (p : E) := by
  simpa using extendComplement_add P e p 0

theorem extendComplement_apply (w : Pᗮ) : extendComplement P e w = (e w : E) := by
  simpa using extendComplement_add P e 0 w
end

theorem qr_tail_invariant {k : ℕ} {α : Type*} {F : (Fin (k+1) → E) → α}
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) v, F (e ∘ v) = F v)
    (u : sphere (0 : E) 1) (a : ℝ) (c : Fin k → ℝ)
    (e : (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u.val)ᗮ) (w : Fin k → (ℝ ∙ u.val)ᗮ) :
    F (Fin.cons (a • u.val) (fun j => c j • u.val + (e (w j) : E))) =
      F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))) := by
  let T := extendComplement (ℝ ∙ u.val) e
  have hu : T u.val = u.val :=
    extendComplement_fixed (ℝ ∙ u.val) e ⟨_,mem_span_singleton_self _⟩
  have hw (j) : T (w j) = (e (w j) : E) := extendComplement_apply _ _ _
  refine Eq.trans ?_ (hinv T _)
  apply congrArg F
  funext i
  cases i using Fin.cases with
  | zero => simp [hu]
  | succ j => simp [hu, hw]

end Matrices
