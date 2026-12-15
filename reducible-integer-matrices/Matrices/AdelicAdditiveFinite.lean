module

public import Matrices.AdelicAdditiveCRT

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField Finset
noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

variable (R K) in
def additiveIntegralMap :
    (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) →+* FiniteAdeleRing R K where
  toFun := RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum R => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite
  map_zero' := by ext v; rfl
  map_one' := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_mul' _ _ := by ext v; rfl

theorem additive_finite_membership {x : FiniteAdeleRing R K} :
    x ∈ Set.range (additiveIntegralMap R K) ↔
      ∀ v : HeightOneSpectrum R, x v ∈ v.adicCompletionIntegers K := by
  constructor
  · rintro ⟨z,rfl⟩ v
    exact (z v).property
  · intro h
    exact ⟨fun v => ⟨x v,h v⟩,by ext v; rfl⟩

theorem additive_diagonal_integral (x : K) :
    algebraMap K (FiniteAdeleRing R K) x ∈ Set.range (additiveIntegralMap R K) ↔
      x ∈ (algebraMap R K).range := by
  rw [additive_finite_membership]
  constructor
  · intro h
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one K x (fun v => ?_)
    have hv := h v
    rw [FiniteAdeleRing.algebraMap_apply,HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    exact hv
  · rintro ⟨y,rfl⟩ v
    exact v.coe_algebraMap_mem R K y

set_option maxHeartbeats 600000 in
theorem additive_local_approx (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    ∃ b : K, x - algebraMap K (v.adicCompletion K) b ∈ v.adicCompletionIntegers K ∧
      ∀ w : HeightOneSpectrum R, w ≠ v →
        algebraMap K (w.adicCompletion K) b ∈ w.adicCompletionIntegers K := by
  have ho : IsOpen {a : v.adicCompletion K | x-a ∈ v.adicCompletionIntegers K} :=
    (Valued.isOpen_integer _).preimage (continuous_const.sub continuous_id)
  obtain ⟨a,ha⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).exists_mem_open ho
    ⟨x,by simp⟩
  obtain ⟨b,hb,h⟩ := additive_principal_part v a
  refine ⟨b,?_,?_⟩
  · rw [← sub_add_sub_cancel x (algebraMap K (v.adicCompletion K) a) _,← map_sub]
    apply (v.adicCompletionIntegers K).toSubring.add_mem ha
    change Valued.v ((a-b : K) : v.adicCompletion K) ≤ 1
    rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  · intro w hw
    change Valued.v (b : w.adicCompletion K) ≤ 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact h w hw

/-- Strong approximation at level one for the additive group. -/
theorem additive_finite_approx (x : FiniteAdeleRing R K) :
    ∃ b : K, x - algebraMap K (FiniteAdeleRing R K) b ∈ Set.range (additiveIntegralMap R K) := by
  classical
  choose b hb h using fun v => additive_local_approx v (x v)
  let S := x.finite_valued_one_lt.toFinset
  refine ⟨∑ v ∈ S, b v,additive_finite_membership.mpr (fun v => ?_)⟩
  change x v - algebraMap K (v.adicCompletion K) (∑ w ∈ S, b w) ∈ v.adicCompletionIntegers K
  rw [map_sum]
  by_cases hv : v ∈ S
  · rw [← add_sum_erase _ _ hv,← sub_sub]
    exact (v.adicCompletionIntegers K).sub_mem (hb v)
      ((v.adicCompletionIntegers K).sum_mem fun w hw => h w v (mem_erase.mp hw).1.symm)
  · have hh : Valued.v (x v) ≤ 1 := not_lt.mp (fun h => hv ((Set.Finite.mem_toFinset _).mpr h))
    exact (v.adicCompletionIntegers K).sub_mem hh
      ((v.adicCompletionIntegers K).sum_mem fun w hw => h w v (fun he => hv (he.symm ▸ hw)))

end
end Matrices
