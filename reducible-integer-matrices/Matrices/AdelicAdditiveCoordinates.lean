module

public import Matrices.AdelicAdditiveBasisIntegral
public import Matrices.PrescribedFiniteCoordinates

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

def finiteBlockBasis : (Fin n → FinRing ℚ) ≃+ (Fin a → FinRing K) where
  toFun x i := finiteBasisEquiv K (fun j => x (e.symm (i,j)))
  invFun y k := (finiteBasisEquiv K).symm (y (e k).1) (e k).2
  left_inv x := by
    funext k
    simp
  right_inv y := by
    funext i
    simp
  map_add' x y := by
    funext i
    exact map_add (finiteBasisEquiv K) (fun j => x (e.symm (i,j))) (fun j => y (e.symm (i,j)))

def finiteCoords : FinCoords K n a where
  φ := finiteExtensionMap K
  u := finiteBlockBasis e
  smul t x := funext fun i => finiteBasisEquiv_smul K t (fun j => x (e.symm (i,j)))
  integers x := by
    change (∀ i, finiteBasisEquiv K (fun j => x (e.symm (i,j))) ∈ _) ↔ _
    simp_rw [finiteBasisEquiv_integral]
    exact ⟨fun h k => by simpa using h (e k).1 (e k).2,fun h _ _ => h _⟩
  scalar _ h := finiteExtensionMap_integral K h
  cont := continuous_pi fun _ => (finiteBasisEquiv_continuous K).comp
    (continuous_pi fun _ => continuous_apply _)
  symm := continuous_pi fun k => (continuous_apply (e k).2).comp
    ((finiteBasisEquiv_symm_continuous K).comp (continuous_apply (e k).1))

def rationalCoords : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K) where
  toFun x i := (finiteIntegralBasis K).equivFun.symm (fun j => x (e.symm (i,j)))
  invFun y k := (finiteIntegralBasis K).equivFun (y (e k).1) (e k).2
  left_inv x := by
    funext k
    simp only [LinearEquiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv y := by
    funext i
    simp
  map_add' x y := by
    funext i
    exact map_add (finiteIntegralBasis K).equivFun.symm
      (fun j => x (e.symm (i,j))) (fun j => y (e.symm (i,j)))
  map_smul' t x := by
    funext i
    exact map_smul (finiteIntegralBasis K).equivFun.symm t (fun j => x (e.symm (i,j)))

theorem finiteCoords_diagonal (x : Fin n → ℚ) :
    (finiteCoords e).u (fun i => algebraMap ℚ (FinRing ℚ) (x i)) =
      fun j => algebraMap K (FinRing K) (rationalCoords e x j) :=
  funext fun i => finiteBasisEquiv_diagonal K (fun j => x (e.symm (i,j)))

end
end Matrices.Prescribed
