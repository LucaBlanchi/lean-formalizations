module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Matrix Finset
open scoped Classical
noncomputable section

variable (E : Type*) [Field E] [Fintype E] (n : ℕ)

def finiteGLSet : Finset (Matrix (Fin n) (Fin n) E) :=
  univ.filter (fun M => M.det ≠ 0)

def finiteGLSetEquiv : GL (Fin n) E ≃ {M : Matrix (Fin n) (Fin n) E // M ∈ finiteGLSet E n} where
  toFun g := ⟨g.val,by simp [finiteGLSet,isUnit_iff_ne_zero.mp (g.val.isUnit_iff_isUnit_det.mp g.isUnit)]⟩
  invFun M := GeneralLinearGroup.mkOfDetNeZero M.val (by simpa [finiteGLSet] using M.property)
  left_inv g := by apply Units.ext;rfl
  right_inv M := by apply Subtype.ext;rfl

 theorem finiteGLSet_card : (finiteGLSet E n).card =
    ∏ i : Fin n, ((Fintype.card E)^n-(Fintype.card E)^i.val) := by
  have he : (finiteGLSet E n).card = Nat.card (GL (Fin n) E) := by
    rw [Nat.card_congr (finiteGLSetEquiv E n),Nat.card_eq_fintype_card]
    exact (Fintype.card_coe (finiteGLSet E n)).symm
  exact he.trans (Matrix.card_GL_field (𝔽:=E) (n:=n))

end
end Matrices
