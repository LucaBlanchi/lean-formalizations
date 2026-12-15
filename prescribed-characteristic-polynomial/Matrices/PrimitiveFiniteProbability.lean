module

public import Matrices.PrimitiveFiniteSet
public import Matrices.UniformNormProduct

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField IsDedekindDomain Finset
open scoped Classical ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (a : ℕ)
local instance primitiveProbability_places_countable : Countable (HeightOneSpectrum (𝓞 K)) :=
  finite_places_countable (𝓞 K) K

 theorem residueAt_card (v : HeightOneSpectrum (𝓞 K)) :
    Fintype.card (ResidueAt K v) = v.asIdeal.absNorm :=
  (Nat.card_eq_fintype_card (α:=ResidueAt K v)).symm.trans (completionResidue_card K v)

 theorem finitePrimitiveResidues_card (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (finitePrimitiveResidues K a S).card = ∏ v : S, (v.val.asIdeal.absNorm^a-1) := by
  simp [finitePrimitiveResidues,Fintype.card_piFinset,card_erase_of_mem,Finset.mem_univ,
    residueAt_card]

 theorem finitePrimitive_probability (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (integralVectorMeasure K a {x | ∀ v ∈ S, ∃ i : Fin a, IsUnit (x i v)}).toReal =
      ∏ v : S, (1-1/(v.val.asIdeal.absNorm:ℝ)^a) := by
  have he := finite_pushforward_finset (integralVectorMeasure K a)
    (integralResidueVector K a S) (integralResidueVector_measurable K a S)
    (integralResidueVector_surjective K a S) (finitePrimitiveResidues K a S)
  have hset : (integralResidueVector K a S) ⁻¹' (finitePrimitiveResidues K a S : Set _) =
      {x | ∀ v ∈ S, ∃ i : Fin a, IsUnit (x i v)} := by
    ext x
    exact integralResidueVector_good K a S x
  rw [hset] at he
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,finitePrimitiveResidues_card,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,residueAt_card,Nat.cast_prod,Nat.cast_pow,
    ]
  rw [←Finset.prod_inv_distrib,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  have hq : 0 < (v.val.asIdeal.absNorm:ℝ) := by exact_mod_cast (show 0 < v.val.asIdeal.absNorm by have h := additiveNorm_gt v.val;omega)
  have hqn : 1 ≤ v.val.asIdeal.absNorm^a := one_le_pow₀ (by have h:=additiveNorm_gt v.val;omega)
  rw [Nat.cast_sub hqn,Nat.cast_pow,Nat.cast_one,one_div]
  field_simp

end
end Matrices
