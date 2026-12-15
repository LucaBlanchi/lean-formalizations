module

public import Matrices.AdelicAdditiveNormSum
public import Matrices.AdelicAdditiveFiniteFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace WithZero Set
open scoped Classical Topology
noncomputable section

abbrev FiniteAdd (K : Type*) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K

variable {K : Type*} [Field K] [NumberField K]

def finiteLevel (K : Type*) [Field K] [NumberField K] (m : ℕ+) : AddSubgroup (FiniteAdd K) :=
  ((integralFiniteMap K).range.toAddSubgroup).map (AddMonoidHom.mulLeft (m.val : FiniteAdd K))

theorem mem_finiteLevel {x : FiniteAdd K} {m : ℕ+} :
    x ∈ finiteLevel K m ↔ ∃ z ∈ (integralFiniteMap K).range, (m.val : FiniteAdd K) * z = x := Iff.rfl

theorem finiteLevel_le (m : ℕ+) : finiteLevel K m ≤ (integralFiniteMap K).range.toAddSubgroup := by
  rintro _ ⟨z,hz,rfl⟩
  exact Subring.mul_mem _ (⟨_,map_natCast _ _⟩) hz

theorem finiteLevel_mul_le (m n : ℕ+) : finiteLevel K (m*n) ≤ finiteLevel K m := by
  rintro x hx
  obtain ⟨z,hz,rfl⟩ := mem_finiteLevel.mp hx
  exact mem_finiteLevel.mpr ⟨n.val*z,Subring.mul_mem _ (⟨_,map_natCast _ _⟩) hz,by
    simp [mul_assoc]⟩

theorem finiteLevel_compact (K : Type*) [Field K] [NumberField K] (m : ℕ+) :
    IsCompact (finiteLevel K m : Set (FiniteAdd K)) :=
  (additiveIntegralMap_compact (𝓞 K) K).image
    (continuous_const.mul continuous_id : Continuous (fun x : FiniteAdd K => (m.val : FiniteAdd K)*x))

theorem finiteLevel_eq (K : Type*) [Field K] [NumberField K] (m : ℕ+) :
    (finiteLevel K m : Set (FiniteAdd K)) =
      (fun x => algebraMap K (FiniteAdd K) (m.val : K)⁻¹ * x) ⁻¹' (integralFiniteMap K).range := by
  have hn : (m.val : K) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have he : algebraMap K (FiniteAdd K) (m.val : K)⁻¹ * (m.val : FiniteAdd K) = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdd K)),← map_mul,inv_mul_cancel₀ hn,map_one]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_finiteLevel.mp hx
    simpa [← mul_assoc,he] using hz
  · intro hx
    exact mem_finiteLevel.mpr ⟨_,hx,by rw [← mul_assoc,mul_comm (m.val : FiniteAdd K),he,one_mul]⟩

theorem finiteLevel_open (K : Type*) [Field K] [NumberField K] (m : ℕ+) :
    IsOpen (finiteLevel K m : Set (FiniteAdd K)) := by
  rw [finiteLevel_eq]
  exact (integralFiniteMap_openEmbedding K).isOpen_range.preimage
    (continuous_const.mul continuous_id)

theorem finiteLevel_zero {x : FiniteAdd K} (hx : ∀ m : ℕ+, x ∈ finiteLevel K m) : x = 0 := by
  ext v : 1
  change x v = 0
  by_contra hv
  obtain ⟨n,hn,_⟩ := exists_exp_neg_natCast_lt_and_lt (Valued.v.ne_zero_iff.mpr hv)
    (Valued.v.ne_zero_iff.mpr hv)
  let m : ℕ+ := ⟨(v.asIdeal^n).absNorm,by rw [map_pow];exact pow_pos (by have := additiveNorm_gt v;omega) _⟩
  have hq : v.intValuation (m.val : 𝓞 K) ≤ exp (-(n:ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ _).mpr (Ideal.absNorm_mem _)
  have he : Valued.v (x v) ≤ exp (-(n:ℤ)) := by
    obtain ⟨z,hz,h⟩ := mem_finiteLevel.mp (hx m)
    rw [← h,← map_natCast (algebraMap K (FiniteAdd K)),← map_natCast (algebraMap (𝓞 K) K)]
    change Valued.v ((algebraMap K (v.adicCompletion K) _) * z v) ≤ _
    erw [map_mul,HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K (m.val : 𝓞 K)),v.valuation_of_algebraMap]
    exact (mul_le_mul_of_nonneg_left (show Valued.v (z v) ≤ 1 from additive_finite_membership.mp hz v) zero_le).trans (by rw [mul_one]; exact hq)
  exact hn.not_ge he

end
end Matrices
