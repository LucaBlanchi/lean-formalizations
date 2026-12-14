module

public import OdlyzkoPoonen.Analysis.LatticeGaussianVolume
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace AiMath.Littlewood
noncomputable section
open Polynomial OdlyzkoPoonen MeasureTheory Matrix
open scoped BigOperators Classical

/-- One complete period for differences of d+1 binomial counts: minus the
all-ones vector, then each standard basis vector. -/
def collisionVector (d : ℕ) : Fin (d+1) → Fin d → ℤ :=
  Fin.cases (fun _ => -1) (fun i => Pi.single i 1)

def collisionPeriod (d j : ℕ) : Fin d → ℤ :=
  collisionVector d ⟨j%(d+1),Nat.mod_lt _ (by omega)⟩

def collisionBasisEmbedding (d : ℕ) : Fin d ↪ Fin (d+1) :=
  ⟨Fin.succ,Fin.succ_injective d⟩

theorem collisionVector_basis (d : ℕ) (i : Fin d) :
    collisionVector d (collisionBasisEmbedding d i)=Pi.single i 1 := by
  simp [collisionVector,collisionBasisEmbedding]

theorem collisionPeriod_periodic (d j : ℕ) : collisionPeriod d (j+(d+1))=collisionPeriod d j := by
  simp only [collisionPeriod,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem collisionVector_sum (d : ℕ) : ∑ j : Fin (d+1),collisionVector d j=0 := by
  ext i
  simp [Fin.sum_univ_succ,collisionVector,Pi.single_apply,Finset.sum_apply]

theorem collisionPeriod_sum (d : ℕ) : ∑ j : Fin (d+1),collisionPeriod d j.val=0 := by
  simpa only [collisionPeriod,Nat.mod_eq_of_lt (Fin.isLt _)] using collisionVector_sum d

theorem collisionGramMatrix (d : ℕ) : latticeGramMatrix (collisionVector d)=
    (1 : Matrix (Fin d) (Fin d) ℝ)+Matrix.of (fun _ _ => 1) := by
  ext i j
  simp only [latticeGramMatrix,Matrix.mul_apply,Matrix.transpose_apply,latticeCoordinateMatrix,
    Fin.sum_univ_succ,collisionVector,Fin.cases_zero,Fin.cases_succ,Matrix.add_apply,
    Matrix.one_apply,Matrix.of_apply]
  by_cases hij : i=j
  · subst j
    simp [Pi.single_apply,eq_comm]
  · simp [Pi.single_apply,hij,Ne.symm hij,eq_comm]

theorem collisionGramMatrix_det (d : ℕ) : (latticeGramMatrix (collisionVector d)).det=(d:ℝ)+1 := by
  have hones : (replicateCol Unit (fun _ : Fin d => (1:ℝ)))*
      (replicateRow Unit (fun _ : Fin d => (1:ℝ)))=Matrix.of (fun _ _ => (1:ℝ)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [collisionGramMatrix,← hones,Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,add_comm]

/-- The determinant and volume supplying the exact constant in (4.3). -/
theorem collisionGaussianVolume (d : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d),Real.exp (-cosineQuadraticForm
      (fun i : Fin (d+1) => Real.pi • integerLinearForm (collisionVector d i)) x))=
      Real.pi^(-(d:ℝ)/2)/Real.sqrt ((d:ℝ)+1) := by
  simpa only [collisionGramMatrix_det,Fintype.card_fin] using
    lattice_gaussian_volume (collisionVector d) (collisionBasisEmbedding d) (collisionVector_basis d)

#print axioms collisionGramMatrix_det
#print axioms collisionGaussianVolume
end
end AiMath.Littlewood
