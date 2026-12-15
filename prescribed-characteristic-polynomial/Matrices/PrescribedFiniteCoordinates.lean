module

public import Matrices.PrescribedFinitePull

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
noncomputable section

/-- Finite adelic coordinates of an integral basis in a vector space over K. -/
structure FinCoords (K : Type) [Field K] [NumberField K] (n a : ℕ) where
  φ : FinRing ℚ →+* FinRing K
  u : (Fin n → FinRing ℚ) ≃+ (Fin a → FinRing K)
  smul : ∀ (t : FinRing ℚ) x, u (t • x) = φ t • u x
  integers : ∀ x, integralVec (u x) ↔ integralVec x
  scalar : ∀ t ∈ finInt ℚ,φ t ∈ finInt K
  cont : Continuous u
  symm : Continuous u.symm

namespace FinCoords
variable {K : Type} [Field K] [NumberField K] {n a : ℕ} (e : FinCoords K n a)

theorem symm_smul (t : FinRing ℚ) (x : Fin a → FinRing K) :
    e.u.symm (e.φ t • x) = t • e.u.symm x := by
  apply e.u.injective
  rw [e.smul,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

def transport (X : Matrix (Fin a) (Fin a) (FinRing K)) :
    Module.End (FinRing ℚ) (Fin n → FinRing ℚ) where
  toFun x := e.u.symm (X *ᵥ e.u x)
  map_add' x y := by rw [map_add,Matrix.mulVec_add,map_add]
  map_smul' t x := by rw [e.smul,Matrix.mulVec_smul,e.symm_smul];rfl

def matrix (X : Matrix (Fin a) (Fin a) (FinRing K)) := LinearMap.toMatrix' (e.transport X)

theorem matrix_apply (X : Matrix (Fin a) (Fin a) (FinRing K)) (x : Fin n → FinRing ℚ) :
    e.u (e.matrix X *ᵥ x) = X *ᵥ e.u x := by
  rw [matrix,LinearMap.toMatrix'_mulVec]
  exact e.u.apply_symm_apply _

theorem matrix_mul (X Y : Matrix (Fin a) (Fin a) (FinRing K)) :
    e.matrix (X*Y) = e.matrix X * e.matrix Y := by
  apply Matrix.mulVec_injective
  funext x
  apply e.u.injective
  rw [← Matrix.mulVec_mulVec,matrix_apply,matrix_apply,matrix_apply,Matrix.mulVec_mulVec]

theorem matrix_one : e.matrix 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply e.u.injective
  rw [matrix_apply,Matrix.one_mulVec,Matrix.one_mulVec]

def action : FiniteAdelicGL K a →* FiniteAdelicGL ℚ n where
  toFun h := ⟨e.matrix h.val,e.matrix h.inv,by rw [← matrix_mul,h.val_inv,matrix_one],
    by rw [← matrix_mul,h.inv_val,matrix_one]⟩
  map_mul' x y := Units.ext (e.matrix_mul x.val y.val)
  map_one' := Units.ext e.matrix_one

theorem continuous_matrix_map : Continuous e.matrix := by
  refine continuous_matrix fun i j => ?_
  simp only [matrix,LinearMap.toMatrix'_apply]
  exact (continuous_apply i).comp
    (e.symm.comp (continuous_id.matrix_mulVec (continuous_const (y := e.u (Pi.single j 1)))))

theorem continuous_action : Continuous e.action := by
  apply Units.continuous_iff.mpr
  exact ⟨e.continuous_matrix_map.comp Units.continuous_val,
    e.continuous_matrix_map.comp (Units.continuous_val.comp continuous_inv)⟩

end FinCoords
end
end Matrices.Prescribed
