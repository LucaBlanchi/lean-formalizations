module

public import Matrices.RationalSectionRank
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Submodule Matrix

def PrimitiveVector {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → ℤ, ∑ i,w i*v i = 1

theorem PrimitiveVector.ne_zero {n : ℕ} {v : Fin n → ℤ} (h : PrimitiveVector v) : v ≠ 0 := by
  obtain ⟨w,hw⟩ := h
  intro hv
  simp [hv] at hw

/-- A rational multiple of a primitive integral vector is integral only for an integral multiplier. -/
theorem PrimitiveVector.integral_multiple {n : ℕ} {v : Fin n → ℤ}
    (h : PrimitiveVector v) (z : Fin n → ℤ) {q : ℚ}
    (hq : q • castRatVec (Fin n) v = castRatVec (Fin n) z) :
    ∃ m : ℤ,q=(m:ℚ) ∧ z=m • v := by
  obtain ⟨w,hw⟩ := h
  let m := ∑ i,w i*z i
  have hwq : (∑ i,(w i:ℚ)*(v i:ℚ)) = 1 := by exact_mod_cast hw
  have hqi (i) : q*(v i:ℚ) = (z i:ℚ) := congrFun hq i
  have he : q = (m:ℚ) := by
    calc
      q = q*(∑ i,(w i:ℚ)*(v i:ℚ)) := by rw [hwq,mul_one]
      _ = ∑ i,(w i:ℚ)*(q*(v i:ℚ)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i,(w i:ℚ)*(z i:ℚ) := by simp_rw [hqi]
      _ = (m:ℚ) := by dsimp [m]; push_cast; rfl
  refine ⟨m,he,?_⟩
  funext i
  apply Int.cast_injective (α := ℚ)
  change (z i:ℚ) = ((m*v i:ℤ):ℚ)
  rw [Int.cast_mul,← he]
  exact (hqi i).symm

theorem PrimitiveVector.section_span {n : ℕ} {v : Fin n → ℤ} (h : PrimitiveVector v) :
    rationalSection (span ℚ ({castRatVec (Fin n) v} : Set (Fin n → ℚ))) =
      span ℤ ({v} : Set (Fin n → ℤ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨q,hq⟩ := mem_span_singleton.mp hz
    obtain ⟨m,_,hm⟩ := h.integral_multiple z hq
    exact mem_span_singleton.mpr ⟨m,hm.symm⟩
  · intro hz
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hz
    refine mem_span_singleton.mpr ⟨(m:ℚ),?_⟩
    ext i
    change (m:ℚ)*(v i:ℚ) = (((m • v) i:ℤ):ℚ)
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul]
    norm_cast

end Matrices
