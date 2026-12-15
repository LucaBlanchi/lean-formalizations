module

public import Matrices.PrescribedAdeleJac
public import Matrices.CentralizerPhysical

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {n : ℕ}

def physicalGL (g : LayerGroup n) : AdelicGL ℚ n :=
  (adelicGLProduct ℚ n).symm (GeneralLinearGroup.map ratInfinity.symm.toRingHom g.1,g.2)

theorem physicalArch_volume (g : GL (Fin n) ℝ) (S : Set (Fin n → InfiniteAdeleRing ℚ)) :
    additiveArchVector ℚ n ((GeneralLinearGroup.map ratInfinity.symm.toRingHom g).val.mulVec '' S) =
      ENNReal.ofReal |g.val.det| * additiveArchVector ℚ n S := by
  let e : (Fin n → InfiniteAdeleRing ℚ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ =>
      ⟨ratInfinity.toEquiv,ratInfinity_continuous.measurable, ratInfinity_symm_continuous.measurable⟩
  have he : MeasurePreserving e (additiveArchVector ℚ n) volume :=
    measurePreserving_pi _ _ (fun _ => ratInfinity_preserving)
  have he' (T : Set (Fin n → InfiniteAdeleRing ℚ)) : additiveArchVector ℚ n T = volume (e '' T) := by
    rw [← he.map_eq,e.map_apply,Set.preimage_image_eq _ e.injective]
  let M := (GeneralLinearGroup.map ratInfinity.symm.toRingHom g).val
  have heq : e '' (M.mulVec '' S) = g.val.toLin' '' (e '' S) := by
    rw [Set.image_image,Set.image_image]
    congr 1
    funext x i
    change ratInfinity (∑ j, ratInfinity.symm (g.val i j) * x j) = ∑ j, g.val i j * ratInfinity (x j)
    simp
  rw [he',he' S,heq,Measure.addHaar_image_linearMap,LinearMap.det_toLin']

theorem physicalGL_volume (g : LayerGroup n) : adelicImageVolume (physicalGL g) = layerVolume g := by
  let S := Set.pi (Set.univ : Set (Fin n)) (fun _ => additiveInfinityCell ℚ)
  let V := additiveFiniteUnit ℚ n
  have he : adelicVectorCell ℚ n = additiveRectangle S V := by
    ext x
    exact ⟨fun h => ⟨fun i _ => (h i (Set.mem_univ _)).1,fun i => (h i (Set.mem_univ _)).2⟩,
      fun h i _ => ⟨h.1 i (Set.mem_univ _),h.2 i⟩⟩
  have hm := adelicVectorHaar_cell (K:=ℚ) (n:=n)
  rw [he,additiveRectangle_mass,show additiveFiniteVector ℚ n V = 1 from additiveFiniteUnit_mass ℚ n,
    mul_one] at hm
  rw [adelicImageVolume,he,additiveRectangle_image,additiveRectangle_mass,
    physicalGL,(adelicGLProduct ℚ n).apply_symm_apply,physicalArch_volume]
  unfold layerVolume finiteVolume V
  conv_rhs => rw [← one_mul (_ * _),← hm]
  ac_rfl

end
end Matrices.Prescribed
