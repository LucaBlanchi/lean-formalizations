module

public import Matrices.PrescribedOffTest
public import Matrices.PrescribedAllowedLabels
public import Matrices.PrescribedMovedOverlap

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T D : ℝ} {β : Type}

def testRadius (n : ℕ) (T : ℝ) := (n+1)*(n*T)*(n+1)

def layerSupport (D L : ℝ) (g : Layers (F.dims w)) :=
  Bands (F.dims w) D g ∧ ∀ i,LayerTest (F.standardBlock w i) L (g i)

def offWeight (L : ℝ) (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA)
    (M : BMat (F.dims w)) :=
  ∏ p : UpperPair (countActive w),physicalBlock (g p.val.1) (g p.val.2) L
    (upperConj (mapBlocks (algebraMap ℚ RatA) (unpackBlock M)) u p.val.1 p.val.2)

theorem input_test (ht : 0 ≤ T) (a : F.Inputs w T) (η : GL (BlockIndex (F.dims w)) ℚ)
    {P : Ambient (BlockIndex (F.dims w))}
    (h : smallAmbient n (P * ambientPrincipal _ η⁻¹)) :
    AmbientTest (testRadius n T) (rotate (F.dims w) (inputMatrix a) η) P :=
  AmbientTest.rotate η (smallAmbient_test ht
    ((Fintype.card_congr (orderedBlockIndex (F.dims w))).trans
      ((Fintype.card_fin _).trans (inputs_size a))) (inputMatrix_box a) h)

theorem moved_majorant (ht : 0 ≤ T) (a₀ : F.Inputs w T)
    (d : β → BlockGL (F.dims w) ℚ) (hd : Function.Injective d)
    (hc : ∀ b i,(d b i).val * F.standardBlock w i = F.standardBlock w i * (d b i).val)
    (g : Layers (F.dims w)) (u : blockUnipotent (F.dims w) RatA) :
    (∑' a : Multipliers (F.dims w) (F.Inputs w T) β,
      movedWindow (F.dims w) (inputGL a.1) (d a.2.1) a.2.2 g u⁻¹) ≤
      (overlapCost n : ℝ≥0∞) * (adelicJac (F.dims w) g *
        ∑' M : F.AllowedMatrix w,F.offWeight w (testRadius n T) g u M.val) := by
  let V := Set.indicator {M | F.Allowed w M} (F.offWeight w (testRadius n T) g u)
  have hV (a : Multipliers (F.dims w) (F.Inputs w T) β)
      (h : smallAmbient (∑ i,F.dims w i)
        (parAmbient (F.dims w) g u⁻¹ * ambientPrincipal _ (etaAt (F.dims w) inputGL d a)⁻¹)) :
      1 ≤ V (rotate (F.dims w) (inputMatrix a.1) (etaAt (F.dims w) inputGL d a)) := by
    rw [inputs_size a.1] at h
    have hh := F.allowed_rotate w a.1 (d a.2.1) a.2.2 (hc a.2.1)
    have hh' : rotate (F.dims w) (inputMatrix a.1) (etaAt (F.dims w) inputGL d a) ∈
        {M | F.Allowed w M} := hh
    unfold V
    rw [Set.indicator_of_mem hh']
    have hs := F.input_test w ht a.1 _ h
    exact le_of_eq (Finset.prod_eq_one (fun p _ => upper_test_one _ _ g u hs p.val.1 p.val.2)).symm
  have H := moved_overlap (F.dims w) inputMatrix_injective inputGL hd g u⁻¹ V hV
  rw [inputs_size a₀] at H
  erw [tsum_subtype {M | F.Allowed w M} (F.offWeight w (testRadius n T) g u)]
  exact H

end
end Matrices.Prescribed.Factors
