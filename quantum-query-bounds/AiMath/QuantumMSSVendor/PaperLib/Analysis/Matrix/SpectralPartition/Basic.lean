-- Modified for Quantum: relocated imports and exposed definitions used by the partition proof.
module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0; original attribution retained.
-/
/- Extracted from pinned Formal Papers, Apache-2.0.
Only outer-product definitions and finite sum/PSD lemmas needed by MSS retained.
Original complete source remains under third-party/formal-papers/mss-src. -/
public import Mathlib.Analysis.Matrix.Order
public import AiMath.QuantumMSSVendor.TauCeti.LinearAlgebra.Matrix.PosSemidef

@[expose] public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder
namespace Matrix
section OuterProductSums

/-- Sum of rank-one Hermitian outer products `∑ i : ι, vecMulVec (v i) (star (v i))` over a finite
index type `ι`. -/
def sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) : Matrix d d 𝕜 :=
  ∑ i : ι, Matrix.vecMulVec (v i) (star (v i))

/-- Definitional expansion of `Matrix.sumVecMulVec`. -/
theorem sumVecMulVec_def {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    sumVecMulVec v = ∑ i : ι, Matrix.vecMulVec (v i) (star (v i)) := by
  rw [sumVecMulVec]

@[simp, grind =]
theorem sumVecMulVec_apply {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) (a b : d) :
    sumVecMulVec v a b = ∑ i : ι, v i a * star (v i b) := by
  simp [sumVecMulVec_def, Matrix.sum_apply, vecMulVec_apply]

/-- Sum of rank-one Hermitian outer products `∑ i ∈ s, vecMulVec (v i) (star (v i))` over a finite
set `s : Finset ι`. -/
def finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    Matrix d d 𝕜 :=
  ∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i))

/-- Definitional expansion of `Matrix.finsetSumVecMulVec`. -/
theorem finsetSumVecMulVec_def {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v = ∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i)) := by
  rw [finsetSumVecMulVec]

@[simp, grind =]
theorem finsetSumVecMulVec_apply {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜)
    (a b : d) :
    finsetSumVecMulVec s v a b = ∑ i ∈ s, v i a * star (v i b) := by
  simp [finsetSumVecMulVec_def, Matrix.sum_apply, vecMulVec_apply]

@[simp, grind =]
theorem finsetSumVecMulVec_univ {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    finsetSumVecMulVec Finset.univ v = sumVecMulVec v := by
  rw [finsetSumVecMulVec_def, sumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_empty {𝕜 ι d : Type*} [RCLike 𝕜] (v : ι → d → 𝕜) :
    finsetSumVecMulVec (∅ : Finset ι) v = 0 := by
  simp [finsetSumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_singleton {𝕜 ι d : Type*} [RCLike 𝕜] (i : ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec ({i} : Finset ι) v = Matrix.vecMulVec (v i) (star (v i)) := by
  simp [finsetSumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_insert {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∉ s) (v : ι → d → 𝕜) :
    finsetSumVecMulVec (insert i s) v =
      Matrix.vecMulVec (v i) (star (v i)) + finsetSumVecMulVec s v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, Finset.sum_insert hi]

/-- Splitting `finsetSumVecMulVec t v` along a subset `s ⊆ t` and its complement `t \ s`. -/
theorem finsetSumVecMulVec_add_sdiff {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v + finsetSumVecMulVec (t \ s) v = finsetSumVecMulVec t v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, finsetSumVecMulVec_def, add_comm,
    Finset.sum_sdiff hst]

/-- Disjoint additivity of `Matrix.finsetSumVecMulVec` on `s ∪ t`. -/
theorem finsetSumVecMulVec_add_of_disjoint {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s t : Finset ι} (hd : Disjoint s t) (v : ι → d → 𝕜) :
    finsetSumVecMulVec (s ∪ t) v = finsetSumVecMulVec s v + finsetSumVecMulVec t v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, finsetSumVecMulVec_def, Finset.sum_union hd]

private lemma posSemidef_vecMulVec_star {𝕜 d : Type*} [RCLike 𝕜] (u : d → 𝕜) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  have heq : Matrix.vecMulVec u (star u) = fun a b ↦ star (star u a) * star u b := by
    ext a b
    simp [vecMulVec_apply]
  rw [heq]
  exact TauCeti.posSemidef_rankOne (star u)

/-- Every `Matrix.finsetSumVecMulVec s v` is positive semidefinite. -/
theorem posSemidef_finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    (finsetSumVecMulVec s v).PosSemidef := by
  rw [finsetSumVecMulVec_def]
  exact Finset.sum_induction _ PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun i _ ↦ posSemidef_vecMulVec_star (v i)

/-- Every `Matrix.sumVecMulVec v` is positive semidefinite. -/
theorem posSemidef_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    (sumVecMulVec v).PosSemidef :=
  finsetSumVecMulVec_univ v ▸ posSemidef_finsetSumVecMulVec Finset.univ v

/-- Loewner monotonicity of `Matrix.finsetSumVecMulVec` with respect to index-set inclusion. -/
theorem finsetSumVecMulVec_mono {𝕜 ι d : Type*} [RCLike 𝕜] {s t : Finset ι} (hst : s ⊆ t)
    (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v ≤ finsetSumVecMulVec t v := by
  classical
  rw [Matrix.le_iff, ← finsetSumVecMulVec_add_sdiff hst v, add_sub_cancel_left]
  exact posSemidef_finsetSumVecMulVec (t \ s) v

/-- Every partial outer-product sum `finsetSumVecMulVec s v` is bounded above in the Loewner order
by the full sum `sumVecMulVec v`. -/
theorem finsetSumVecMulVec_le_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    (s : Finset ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v ≤ sumVecMulVec v := by
  rw [← finsetSumVecMulVec_univ]
  exact finsetSumVecMulVec_mono (Finset.subset_univ s) v

/-- Each summand `vecMulVec (v i) (star (v i))` for `i ∈ s` is Loewner-dominated by
`finsetSumVecMulVec s v`. -/
theorem vecMulVec_le_finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (v : ι → d → 𝕜) :
    Matrix.vecMulVec (v i) (star (v i)) ≤ finsetSumVecMulVec s v := by
  rw [← finsetSumVecMulVec_singleton]
  exact finsetSumVecMulVec_mono (Finset.singleton_subset_iff.mpr hi) v

/-- Each summand `vecMulVec (v i) (star (v i))` is Loewner-dominated by `sumVecMulVec v`. -/
theorem vecMulVec_le_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (i : ι) (v : ι → d → 𝕜) :
    Matrix.vecMulVec (v i) (star (v i)) ≤ sumVecMulVec v :=
  (vecMulVec_le_finsetSumVecMulVec (Finset.mem_univ i) v).trans
    (finsetSumVecMulVec_le_sumVecMulVec Finset.univ v)

/-- Real quadratic form of a symmetric rank-one outer product:
`x ⬝ᵥ (vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_vecMulVec_mulVec {d : Type*} [Fintype d] (u x : d → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) ^ 2 := by
  have hmul : (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) • u := by
    ext a
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

/-- Real quadratic form of `Matrix.finsetSumVecMulVec`:
`x ⬝ᵥ (finsetSumVecMulVec s v) *ᵥ x = ∑ i ∈ s, (v i ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_finsetSumVecMulVec_mulVec {ι d : Type*} [Fintype d] (s : Finset ι)
    (v : ι → d → ℝ) (x : d → ℝ) :
    x ⬝ᵥ (finsetSumVecMulVec s v) *ᵥ x = ∑ i ∈ s, (v i ⬝ᵥ x) ^ 2 := by
  rw [finsetSumVecMulVec_def, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_vecMulVec_mulVec (v i) x

/-- Real quadratic form of `Matrix.sumVecMulVec`:
`x ⬝ᵥ (sumVecMulVec v) *ᵥ x = ∑ i, (v i ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_sumVecMulVec_mulVec {ι d : Type*} [Fintype ι] [Fintype d]
    (v : ι → d → ℝ) (x : d → ℝ) :
    x ⬝ᵥ (sumVecMulVec v) *ᵥ x = ∑ i : ι, (v i ⬝ᵥ x) ^ 2 := by
  rw [← finsetSumVecMulVec_univ, dotProduct_finsetSumVecMulVec_mulVec]


end OuterProductSums
end Matrix
