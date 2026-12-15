module

public import Matrices.AdelicAdditiveCoordinates
public import Matrices.PrescribedArchPrincipal

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (e : Fin n ≃ Fin a × FiniteIndex K)

def principalFinite (g : GL (Fin a) K) : FiniteAdelicGL K a :=
  (adelicGLProduct K a (principalGLMap (𝓞 K) K a g)).2

theorem finiteAction_principal (g : GL (Fin a) K) :
    ((finiteCoords e).action (principalFinite g)).val =
      (restrictEntries (rationalCoords e) (rationalCoords e) g.val).map
        (algebraMap ℚ (FinRing ℚ)) := by
  let M := restrictEntries (rationalCoords e) (rationalCoords e) g.val
  let φ := algebraMap ℚ (FinRing ℚ)
  let ψ := algebraMap K (FinRing K)
  have he (x : Fin n → ℚ) :
      (finiteCoords e).matrix (principalFinite g).val *ᵥ (fun i => φ (x i)) =
        fun i => φ ((M *ᵥ x) i) := by
    apply (finiteCoords e).u.injective
    rw [FinCoords.matrix_apply,finiteCoords_diagonal,finiteCoords_diagonal]
    unfold M
    rw [restrictEntries_mulVec]
    exact funext fun i => (ψ.map_mulVec g.val (rationalCoords e x) i).symm
  change (finiteCoords e).matrix (principalFinite g).val = M.map φ
  ext i j : 1
  have hh := congrFun (he (Pi.single j 1)) i
  have hx : (fun k : Fin n => φ ((Pi.single j (1 : ℚ) : Fin n → ℚ) k)) =
      Pi.single j (1 : FinRing ℚ) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [hx,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
  exact hh

end
end Matrices.Prescribed
