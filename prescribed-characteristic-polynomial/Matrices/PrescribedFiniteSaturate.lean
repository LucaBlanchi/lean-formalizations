module

public import Matrices.PrescribedFiniteCoordinates
public import Matrices.PrescribedFiniteIntegral

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
noncomputable section

theorem col_sum {R : Type} [CommRing R] {n a : ℕ} (X : Matrix (Fin a) (Fin n) R)
    (x : Fin n → R) : X *ᵥ x = ∑ j,x j • X.col j := by
  ext i
  simp [mulVec,dotProduct,mul_comm]

namespace FinCoords
variable {K : Type} [Field K] [NumberField K] {n a : ℕ} (e : FinCoords K n a)
    (g : FiniteAdelicGL ℚ n)

def generators : Matrix (Fin a) (Fin n) (FinRing K) :=
  Matrix.of fun i j => e.u (g.inv.col j) i

theorem generators_apply (x : Fin n → FinRing ℚ) :
    e.generators g *ᵥ (fun j => e.φ (x j)) = e.u (g.inv *ᵥ x) := by
  rw [col_sum,col_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (e.smul _ _).symm

theorem generators_inverse :
    ∃ Y : Matrix (Fin n) (Fin a) (FinRing K), e.generators g * Y = 1 := by
  let y (i : Fin a) := g.val *ᵥ (e.u.symm (Pi.single i 1))
  let Y := Matrix.of fun j i => e.φ (y i j)
  refine ⟨Y,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.one_mulVec]
  change e.generators g *ᵥ (fun j => e.φ (y i j)) = _
  rw [generators_apply]
  unfold y
  rw [Matrix.mulVec_mulVec,g.inv_val,Matrix.one_mulVec,AddEquiv.apply_symm_apply]

theorem generators_action (h : FiniteAdelicGL K a) :
    e.generators (g * e.action h) = h.inv * e.generators g := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  change e.u ((e.matrix h.inv * g.inv).col i) = h.inv *ᵥ e.u (g.inv.col i)
  rw [Matrix.col_mul_eq_mulVec_col,matrix_apply]

def normalized :=
  (∀ i j,e.generators g i j ∈ finInt K) ∧
  ∃ N : Matrix (Fin n) (Fin a) (FinRing K),
    (∀ i j,N i j ∈ finInt K) ∧ e.generators g * N = 1

theorem exists_normalized :
    ∃ h : FiniteAdelicGL K a, e.normalized (g * e.action h) := by
  obtain ⟨Y,hY⟩ := e.generators_inverse g
  obtain ⟨h,hh⟩ := finite_saturate _ Y hY
  refine ⟨h,?_⟩
  rw [normalized,generators_action]
  exact hh

end FinCoords
end
end Matrices.Prescribed
