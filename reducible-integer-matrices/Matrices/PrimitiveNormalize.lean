module

public import Matrices.PrimitiveVector
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section


namespace Matrices
open Submodule

variable {n : ℕ}

theorem PrimitiveVector.neg {v : Fin n → ℤ} (h : PrimitiveVector v) : PrimitiveVector (-v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨-w,?_⟩
  simpa only [Pi.neg_apply,neg_mul_neg] using hw

/-- Every nonzero integral vector has a primitive part and a positive integral content. -/
theorem primitive_normalize (v : Fin n → ℤ) (hv : v ≠ 0) :
    ∃ (d : ℕ) (u : Fin n → ℤ), 0 < d ∧ PrimitiveVector u ∧ v=(d:ℤ) • u := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range v)
  let g := Submodule.IsPrincipal.generator I
  have hg : g ≠ 0 := by
    intro he
    have hb : I=⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr he
    apply hv
    funext i
    have hi : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    change v i=0
    simpa only [hb,Ideal.mem_bot] using hi
  have hdiv (i : Fin n) : g ∣ v i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
  choose u hu using hdiv
  have hm : g ∈ span ℤ (Set.range v) := Submodule.IsPrincipal.generator_mem I
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  have hs : g*(∑ i,w i*u i)=g := by
    calc
      _ = ∑ i,w i*v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hu i]
        ring
      _ = g := by simpa only [smul_eq_mul] using hw
  have hp : PrimitiveVector u := ⟨w,mul_left_cancel₀ hg (by simpa using hs)⟩
  by_cases hpos : 0 < g
  · refine ⟨g.toNat,u,(by omega),hp,?_⟩
    ext i
    rw [Int.toNat_of_nonneg hpos.le]
    exact hu i
  · have hneg : 0 < -g := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hg)
    refine ⟨(-g).toNat,-u,(by omega),hp.neg,?_⟩
    ext i
    rw [Int.toNat_of_nonneg hneg.le]
    change v i=(-g)*(-u i)
    rw [neg_mul_neg]
    exact hu i

end Matrices
