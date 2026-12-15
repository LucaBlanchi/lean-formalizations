module

public import Matrices.IntegerOrthogonal
public import Matrices.PrimitiveNormalize
public import Matrices.BinaryCylinder

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

theorem intVector_injective : Function.Injective (euclideanIntVector (n := n)) := by
  intro u v h
  funext i
  exact Int.cast_injective (α := ℝ) (by rw [← euclideanIntVector_apply,← euclideanIntVector_apply,h])

theorem intVector_ne {v : Fin n → ℤ} (h : v ≠ 0) : euclideanIntVector v ≠ 0 := by
  intro he
  exact h (intVector_injective (he.trans (by ext; simp [euclideanIntVector_apply])))

theorem intVector_mem (v : Fin n → ℤ) : euclideanIntVector v ∈ euclideanIntegerLattice n := by
  change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
  rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
  exact mem_realIntegerLattice.mpr ⟨v,rfl⟩

theorem intVector_smul (v : Fin n → ℤ) (d : ℕ) :
    euclideanIntVector ((d:ℤ) • v) = (d:ℝ) • euclideanIntVector v := by
  ext i
  simp [euclideanIntVector_apply]

theorem intVectors_finite (n : ℕ) (X : ℝ) :
    {v : Fin n → ℤ | v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ X}.Finite := by
  let L := euclideanIntegerLattice n
  have hf : (closedBall 0 X ∩ (L : Set (EuclideanSpace ℝ (Fin n)))).Finite := by
    change ((_ : Set (EuclideanSpace ℝ (Fin n))) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact (hf.preimage intVector_injective.injOn).subset fun v hv =>
    ⟨by simpa using hv.2,intVector_mem v⟩

def nonzeroVectors (n : ℕ) (X : ℝ) := (intVectors_finite n X).toFinset

@[simp] theorem mem_nonzeroVectors {X : ℝ} {v : Fin n → ℤ} :
    v ∈ nonzeroVectors n X ↔ v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ X := Set.Finite.mem_toFinset _

open scoped Classical in
def primitiveVectors (n : ℕ) (X : ℝ) := (nonzeroVectors n X).filter PrimitiveVector

@[simp] theorem mem_primitiveVectors {X : ℝ} {v : Fin n → ℤ} :
    v ∈ primitiveVectors n X ↔ PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ X := by
  classical
  rw [primitiveVectors,Finset.mem_filter,mem_nonzeroVectors]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero,h.2⟩,h.1⟩⟩

theorem nonzeroVectors_card (n : ℕ) {X : ℝ} (hx : 1 ≤ X) :
    ((nonzeroVectors n X).card : ℝ) ≤ 3^n * X^n := by
  let f := fun v : ↥(nonzeroVectors n X) => euclideanIntVector v.val
  have hh (v : ↥(nonzeroVectors n X)) (i) : |f v i| ≤ X :=
    (show |f v i| ≤ ‖f v‖ by simpa using PiLp.norm_apply_le (f v) i).trans
      (mem_nonzeroVectors.mp v.property).2
  have h := integer_box_width f (intVector_injective.comp Subtype.val_injective) (fun _ => intVector_mem _)
    (fun _ => 2*X) (fun _ => by linarith) (fun u v i => Or.inl ((abs_sub _ _).trans
      (by linarith [hh u i,hh v i])))
  simp only [Fintype.card_coe,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [← mul_pow]
  exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)

end
end Matrices
