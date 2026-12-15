module

public import Matrices.AdelicAdditiveStabilizer
public import Matrices.AdelicProductHaar

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem finiteIntegral_entries (A : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) :
    A ∈ (integralMatrixMap K n).range ↔ ∀ i j, A i j ∈ (integralFiniteMap K).range := by
  constructor
  · rintro ⟨M,rfl⟩ i j
    exact ⟨M i j,rfl⟩
  · intro h
    choose m hm using h
    exact ⟨Matrix.of m,Matrix.ext hm⟩

theorem finiteIntegral_stabMat (u : Fin n → FiniteAdeleRing (𝓞 K) K)
    (Y : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) :
    additiveStabMat u Y ∈ (integralMatrixMap K (n+1)).range ↔
      (∀ i, u i ∈ (integralFiniteMap K).range) ∧ Y ∈ (integralMatrixMap K n).range := by
  rw [finiteIntegral_entries,finiteIntegral_entries]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h 0 i.succ,
      fun i j => by simpa using h i.succ j.succ⟩
  · rintro ⟨hu,hY⟩ i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hu,hY]

theorem additiveStabilizer_inv {R : Type*} [CommRing R] (u : Fin n → R) (Y : GL (Fin n) R) :
    (additiveStabilizer u Y)⁻¹ = additiveStabilizer (-(u ᵥ* Y.inv)) Y⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [additiveStabilizer_mul,mul_inv_cancel]
  change additiveStabilizer (-(u ᵥ* Y.inv) + u ᵥ* Y.inv) 1 = 1
  rw [neg_add_cancel]
  apply Units.ext
  change additiveStabMat 0 1 = 1
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

theorem finiteIntegral_stabilizer (u : Fin n → FiniteAdeleRing (𝓞 K) K) (Y : FiniteAdelicGL K n) :
    additiveStabilizer u Y ∈ IntegralFiniteGL K (n+1) ↔
      (∀ i, u i ∈ (integralFiniteMap K).range) ∧ Y ∈ IntegralFiniteGL K n := by
  let S := (integralMatrixMap K (n+1)).range
  change (additiveStabMat u Y.val ∈ S ∧ ((additiveStabilizer u Y)⁻¹).val ∈ S) ↔ _
  rw [additiveStabilizer_inv]
  change (additiveStabMat u Y.val ∈ _ ∧ additiveStabMat (-(u ᵥ* Y.inv)) Y.inv ∈ _) ↔ _
  rw [finiteIntegral_stabMat,finiteIntegral_stabMat]
  constructor
  · rintro ⟨⟨hu,hy⟩,_,hz⟩
    exact ⟨hu,hy,hz⟩
  · rintro ⟨hu,hy,hz⟩
    refine ⟨⟨hu,hy⟩,?_,hz⟩
    intro i
    change -(∑ j, u j * Y.inv j i) ∈ (integralFiniteMap K).range
    apply Subring.neg_mem
    apply Subring.sum_mem
    exact fun j _ => Subring.mul_mem _ (hu j) ((finiteIntegral_entries _).mp hz j i)

end
end Matrices
