module

public import Matrices.PrescribedRatGrid
public import Matrices.BlockUnipotentMap
public import Matrices.PrescribedParSplit
public import Matrices.PrescribedWindowMass
public import Matrices.PrescribedLayerGroup

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory IsDedekindDomain Matrix
open scoped ENNReal
noncomputable section

def ratArch : RatA →+* ℝ := (RingHom.fst _ _).comp ratSplit.toRingHom
def ratFinite : RatA →+* FinRing ℚ := RingHom.snd _ _

theorem ratArch_principal (x : ℚ) : ratArch (algebraMap ℚ RatA x) = (x : ℝ) :=
  ratInfinity_principal x

variable {r : ℕ} (m : Fin r → ℕ)

def uJoin (z : UnipotentCoordinates m ℝ × UnipotentCoordinates m (FinRing ℚ)) :
    blockUnipotent m RatA :=
  unipotentFromCoordinates m RatA (joinUpper m z)

theorem uJoin_arch (z : UnipotentCoordinates m ℝ × UnipotentCoordinates m (FinRing ℚ)) :
    unipotentMap m ratArch (uJoin m z) = unipotentFromCoordinates m ℝ z.1 := by
  rw [uJoin,unipotentMap_fromCoords]
  congr 1
  funext p
  ext i j
  exact congrArg Prod.fst (ratSplit.apply_symm_apply (z.1 p i j,z.2 p i j))

theorem uJoin_finite (z : UnipotentCoordinates m ℝ × UnipotentCoordinates m (FinRing ℚ)) :
    unipotentMap m ratFinite (uJoin m z) = unipotentFromCoordinates m (FinRing ℚ) z.2 := by
  rw [uJoin,unipotentMap_fromCoords]
  rfl

theorem uJoin_preserving : MeasurePreserving (uJoin m)
    ((Measure.pi (upperGrid m (volume : Measure ℝ))).prod
      (Measure.pi (upperGrid m (additiveFiniteHaar (𝓞 ℚ) ℚ))))
    (unipotentHaar m RatA (upperGrid m (additiveAdeleHaar (𝓞 ℚ) ℚ))) := by
  have hb : BorelSpace (UnipotentCoordinates m RatA) :=
    inferInstanceAs (BorelSpace (∀ a : UpperPair r, Fin (m a.val.1) → Fin (m a.val.2) → RatA))
  refine MeasurePreserving.comp (f:=joinUpper m) (g:=unipotentCoordinatesHomeomorph m RatA)
    ?_ (joinUpper_preserving m)
  exact ⟨(unipotentCoordinatesHomeomorph m RatA).continuous.measurable,rfl⟩

instance layerHaar_sigmaFinite (n : ℕ) : SigmaFinite (layerHaar n) := by
  unfold layerHaar
  infer_instance

abbrev Layers := ∀ i,LayerGroup (m i)
def layersHaar := Measure.pi fun i => layerHaar (m i)
def layersJoin (g : DiagGroup m × (∀ i,FiniteAdelicGL ℚ (m i))) : Layers m :=
  fun i => (g.1 i,g.2 i)

theorem layersJoin_preserving : MeasurePreserving (layersJoin m)
    ((diagHaar m).prod (Measure.pi fun i => finiteAdelicHaar ℚ (m i))) (layersHaar m) := by
  exact pair_preserving (μ:=fun i => realGLHaar (Fin (m i)))
    (ν:=fun i => finiteAdelicHaar ℚ (m i))
    (ρ:=fun i => layerHaar (m i)) (f:=fun _ => id)
    (fun _ => MeasurePreserving.id _)

end
end Matrices.Prescribed
