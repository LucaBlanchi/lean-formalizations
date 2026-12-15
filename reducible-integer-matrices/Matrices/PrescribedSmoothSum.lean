module

public import Matrices.PrescribedSmooth

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T D : ℝ} {β : Type}

def smoothSum (T : ℝ) (d : β → BlockGL (F.dims w) ℚ)
    (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA) :=
  ∑' b,∑' v : blockUnipotent (F.dims w) ℚ,F.smooth w T
    (g * fun i => layerPrincipal _ (d b i))
    (adelicUnipotentDiagonal ℚ _ (d b) u⁻¹ * unipotentMap _ (algebraMap ℚ RatA) v)

theorem smoothSum_eq (d : β → BlockGL (F.dims w) ℚ)
    (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA) :
    F.smoothSum w T d g u = ∑' a : Multipliers (F.dims w) (F.Inputs w T) β,
      movedWindow (F.dims w) (inputGL a.1) (d a.2.1) a.2.2 g u⁻¹ := by
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm,ENNReal.tsum_prod']
  rfl

theorem smoothSum_support (ht : 0 ≤ T)
    (hb : ∀ a : F.Inputs w T,BoundedWindow (F.dims w) n D (inputGL a))
    (d : β → BlockGL (F.dims w) ℚ)
    (hc : ∀ b i,(d b i).val * F.standardBlock w i = F.standardBlock w i * (d b i).val)
    (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA)
    (h : F.smoothSum w T d g u ≠ 0) : F.layerSupport w D (testRadius n T) g := by
  by_contra he
  apply h
  rw [F.smoothSum_eq]
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  rw [movedWindow_eq, windowAt]
  have hh : parAmbient (F.dims w) g u⁻¹ * ambientPrincipal _
        (blockPair _ (d a.2.1) a.2.2 * (inputGL a.1)⁻¹) ∉
      {z | smallAmbient (∑ i,F.dims w i) z} := by
    intro hz
    rw [Set.mem_ofPred,inputs_size a.1,← inv_inv (blockPair _ _ _),← _root_.mul_inv_rev] at hz
    exact he ⟨bounded_pair _ (hb a.1) (d a.2.1) a.2.2 g u⁻¹ hz,
      test_diagonal _ (F.allowed_rotate w a.1 (d a.2.1) a.2.2 (hc a.2.1)).1 g u⁻¹
        (F.input_test w ht a.1 _ hz)⟩
  rw [Set.indicator_of_notMem hh,mul_zero]

end
end Matrices.Prescribed.Factors
