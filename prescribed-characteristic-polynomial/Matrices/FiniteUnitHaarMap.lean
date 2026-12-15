module

public import Matrices.FiniteUnitHaar
public import Matrices.AdelicProductHaar

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Topology
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

 theorem finiteUnitHaar_comap :
    (finiteIdelesHaar K).comap (matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)) =
      finiteAdelicHaar K 1 := by
  let : LocallyCompactSpace (FiniteAdelicGL K 1) :=
    (integralFinitePositive K 1).locallyCompactSpace_of_group
  let e := matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)
  have he : IsOpenEmbedding e := e.toHomeomorph.isOpenEmbedding
  have him : e '' (IntegralFiniteGL K 1 : Set (FiniteAdelicGL K 1)) =
      (integralIdeles K : Set (FiniteIdeles K)) := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (matrixOne_integral K g).mpr hg
    · intro hx
      exact ⟨e.symm x,(matrixOne_integral K (e.symm x)).mp (by change e (e.symm x) ∈ integralIdeles K; rwa [e.apply_symm_apply]),e.apply_symm_apply x⟩
  exact openHaar_normalization (finiteIdelesHaar K) (finiteAdelicHaar K 1) e.toMonoidHom he
    (IntegralFiniteGL K 1) (finiteAdelicHaar_integral K 1)
    (by change (finiteIdelesHaar K) (e '' (IntegralFiniteGL K 1 : Set (FiniteAdelicGL K 1))) = 1
        rw [him,finiteIdelesHaar_integral])

 theorem finiteUnitHaar_map :
    Measure.map (matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)) (finiteAdelicHaar K 1) =
      finiteIdelesHaar K := by
  rw [←finiteUnitHaar_comap K]
  have he : MeasurableEmbedding (fun x : FiniteAdelicGL K 1 =>
      matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K) x) :=
    (matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)).toHomeomorph.measurableEmbedding
  rw [he.map_comap,EquivLike.range_eq_univ,Measure.restrict_univ]

end
end Matrices
