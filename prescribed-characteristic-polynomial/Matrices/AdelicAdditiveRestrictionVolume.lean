module

public import Matrices.AdelicAdditiveRectangle
public import Matrices.AdelicAdditiveArchScale

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}

theorem adelicImageVolume_restrict (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K))
    (g : AdelicGL K a) :
    adelicImageVolume g =
      ENNReal.ofReal |(archAction u (adelicGLProduct K a g).1).val.det| *
        finiteVolume (adelicGLProduct K a g).2 := by
  let S := Set.pi (Set.univ : Set (Fin a)) (fun _ => additiveInfinityCell K)
  let V := additiveFiniteUnit K a
  have he : adelicVectorCell K a = additiveRectangle S V := by
    ext x
    exact ⟨fun h => ⟨fun i _ => (h i (Set.mem_univ _)).1,fun i => (h i (Set.mem_univ _)).2⟩,
      fun h i _ => ⟨h.1 i (Set.mem_univ _),h.2 i⟩⟩
  have hm := adelicVectorHaar_cell (K:=K) (n:=a)
  rw [he,additiveRectangle_mass,show additiveFiniteVector K a V = 1 from additiveFiniteUnit_mass K a,
    mul_one] at hm
  rw [adelicImageVolume,he,additiveRectangle_image,additiveRectangle_mass,
    archCoordinates_volume u]
  unfold finiteVolume V
  conv_rhs => rw [← one_mul (_ * _),← hm]
  ac_rfl

theorem FinCoords.adelicImageVolume_restrict (e : FinCoords K n a)
    (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K)) (g : AdelicGL K a) :
    adelicImageVolume g =
      ENNReal.ofReal |(archAction u (adelicGLProduct K a g).1).val.det| *
        finiteVolume (e.action (adelicGLProduct K a g).2) := by
  rw [finiteVolume_action,Prescribed.adelicImageVolume_restrict u]

end
end Matrices.Prescribed
