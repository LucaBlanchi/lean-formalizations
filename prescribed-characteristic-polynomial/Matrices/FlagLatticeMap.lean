module

public import Matrices.MatrixJacobian
public import Matrices.SeparationOrder
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section


namespace Matrices

/-- Determinant of a finite product of endomorphisms of varying dimensions. -/
theorem det_dependent_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    (f : ∀ i, Module.End ℝ (E i)) :
    (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))).det = ∏ i, (f i).det := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let b := fun i => Module.finBasis ℝ (E i)
  let A := LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
    (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i)))
  have ht : A.BlockTriangular Sigma.fst := by
    rintro ⟨i,a⟩ ⟨j,c⟩ (h : j < i)
    simp [A, LinearMap.toMatrix_apply', Pi.basis_apply, Pi.single_eq_of_ne h.ne']
  rw [← LinearMap.det_toMatrix (Pi.basis b), ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [← LinearMap.det_toMatrix (b i), ← Matrix.det_reindex_self (Equiv.sigmaSubtype i)]
  congr 1
  ext a c
  simp [Matrix.reindex_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock,
    Equiv.sigmaSubtype, A, LinearMap.toMatrix_apply', Pi.basis_apply]

abbrev WeakUpperPair (r : ℕ) := {a : Fin r × Fin r // a.1 ≤ a.2}

variable {r : ℕ} {m : Fin r → ℕ}

abbrev FlagLatticeSpace (m : Fin r → ℕ) :=
  ∀ a : WeakUpperPair r, Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℝ

variable (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)

noncomputable def flagLatticeMap : Module.End ℝ (FlagLatticeSpace m) :=
  LinearMap.pi fun a => (matrix_transport (R a.val.1) (R a.val.2)⁻¹).comp (LinearMap.proj a)

@[simp] theorem flagLatticeMap_apply (X : FlagLatticeSpace m) (a : WeakUpperPair r) :
    flagLatticeMap R X a = R a.val.1 * X a * (R a.val.2)⁻¹ := rfl

theorem flagLatticeMap_abs_det (h : ∀ i, (R i).det ≠ 0) :
    |LinearMap.det (flagLatticeMap R)| =
      ∏ a : UpperPair r, |(R a.val.1).det| ^ m a.val.2 / |(R a.val.2).det| ^ m a.val.1 := by
  unfold flagLatticeMap
  rw [det_dependent_pi, Finset.abs_prod]
  simp only [matrix_transport_abs_det, Fintype.card_fin, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, abs_inv, inv_pow, ← div_eq_mul_inv]
  let e : UpperPair r → WeakUpperPair r := fun a => ⟨a.val, a.property.le⟩
  refine (Fintype.prod_of_injective e (fun _ _ h => Subtype.ext (congrArg (fun z : WeakUpperPair r => z.val) h))
    _ _ ?_ (fun _ => rfl)).symm
  rintro ⟨⟨i,j⟩,hij⟩ hn
  change i ≤ j at hij
  rcases hij.eq_or_lt with rfl | hij
  · exact div_self (pow_ne_zero _ (abs_ne_zero.mpr (h i)))
  · exact (hn ⟨⟨(i,j),hij⟩,rfl⟩).elim

end Matrices
