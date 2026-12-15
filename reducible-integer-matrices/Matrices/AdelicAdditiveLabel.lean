module

public import Matrices.AdelicAdditivePhysicalTheta
public import Matrices.PrescribedMovedMajorant

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {s t : Fin (countActive w)}

def labelCost (s t : Fin (countActive w)) (g : LayerGroup (F.dims w s))
    (h : LayerGroup (F.dims w t)) (L : ℝ) :=
  physicalJac g h * ∑' z : F.Label w s t,
    adjacentMean (F.standardBlock w s) (F.standardBlock w t) z.val (physicalBlock g h L)

theorem labelCost_distinct (h : primary w s ≠ primary w t)
    (g : LayerGroup (F.dims w s)) (k : LayerGroup (F.dims w t)) (L : ℝ) :
    F.labelCost w s t g k L = ENNReal.ofReal (2*L)^(F.dims w s*F.dims w t) * 1 := by
  let _ : Unique (F.Label w s t) :=
    ⟨⟨⟨0,fun e => (h e).elim,fun _ => rfl⟩⟩,fun x => Subtype.ext (x.property.2 h)⟩
  exact physical_distinct_edge _ _ (F.standard_sylvester_surjective w h)
    (fun z : F.Label w s t => z.val) g k L

theorem offWeight_majorize {T : ℝ} (a : F.Inputs w T) (hk : 0 < countActive w)
    (g : Layers (F.dims w)) (L : ℝ) (b : Fin (countActive w) → Fin (countActive w) → ℝ≥0∞)
    (hc : ∀ i j : Fin (countActive w), j.val=i.val+1 →
      F.labelCost w i j (g i) (g j) L ≤ ENNReal.ofReal (2*L)^(F.dims w i * F.dims w j)* b i j) :
    adelicJac (F.dims w) g *
      (∫⁻ u in adelicUnipotentCell ℚ (F.dims w), ∑' M : F.AllowedMatrix w, F.offWeight w L g u M.val
          ∂adelicUnipotentHaar ℚ (F.dims w)) ≤
      ENNReal.ofReal (2*L)^(∑ p : UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
        adjacentProduct b := by
  have hcM : Countable (BMat (F.dims w)) := by unfold BMat Matrix; infer_instance
  have hcZ : ∀ i j, Countable (F.Label w i j) := by
    intro i j
    have hcA : Countable (Matrix (Fin (F.dims w i)) (Fin (F.dims w j)) ℚ) := by
      unfold Matrix; infer_instance
    unfold Label; infer_instance
  exact physical_theta_majorize (β := F.Label w) hk
    (fun M : F.AllowedMatrix w => unpackBlock M.val)
    (fun _ _ h => Subtype.ext (congrArg flattenBlock h))
    (fun M => M.property.1.1) (F.standardBlock w) (fun M => M.property.1.2)
    (fun _ _ z => z.val) (fun _ _ h M => F.allowed_label w a M h)
    (fun _ _ _ _ h₁ h₂ y z => F.label_offset w h₁ h₂ y z) g L b hc

end
end Matrices.Prescribed.Factors
