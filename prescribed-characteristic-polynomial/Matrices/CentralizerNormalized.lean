module

public import Matrices.CentralizerRecur
public import Matrices.PrimitiveFiniteMass

@[expose] public section

namespace Matrices
open NumberField MeasureTheory
open scoped ENNReal
noncomputable section

def centralizerStep (k n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.exp (-2*(k:ℝ)*(∑' q : ℕ, 1/(q:ℝ)^2))))⁻¹ *
    (2 * (2^(3*k+1))^(n+1))

theorem centralizerStep_ne_top (k n : ℕ) : centralizerStep k n ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · finiteness

def centralizerW (K : Type*) [Field K] [NumberField K] (a : ℕ) :=
  centralizerBandVolume K a (canonicalAdelicHaar K a) 1 2

def ColumnRatio (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  ∀ (b : Fin (n+1)), 0 ≠ b →
    adelicColumnMeasure b (canonicalAdelicHaar K n) =
      ((adelicSqrtDiscr K)⁻¹ ^ (2*n+1) *
        (Measure.pi (fun _ : Fin (n+1) => additiveFiniteHaar (𝓞 K) K)) {x | localPrimitive x}) •
      canonicalAdelicHaar K (n+1)

theorem centralizer_recurrence_normalized (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (he : ColumnRatio K n) :
    centralizerW K (n+1) ≤ centralizerStep (Module.finrank ℚ K) n *
      adelicSqrtDiscr K ^ (2*n+1) * centralizerW K n := by
  let b : Fin (n+1) := ⟨1,by omega⟩
  have hb : 0 ≠ b := by simp [b,Fin.ext_iff]
  let μ := canonicalAdelicHaar K n
  let ν := canonicalAdelicHaar K (n+1)
  let _ : SigmaFinite μ := by
    unfold μ canonicalAdelicHaar productAdelicHaar
    exact (adelicGLProduct K n).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map
  have hbnd := centralizerRegion_bound hb μ
  rw [show μ = canonicalAdelicHaar K n from rfl,he b hb,Measure.smul_apply,smul_eq_mul] at hbnd
  let c := ENNReal.ofReal (primitiveLowerConstant K)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  let d := adelicSqrtDiscr K
  have hk : d^(2*n+1) * c⁻¹ * (d⁻¹ ^ (2*n+1) * c) = 1 := by
    rw [mul_mul_mul_comm,← mul_pow,ENNReal.mul_inv_cancel (adelicSqrtDiscr_ne_zero K)
      (adelicSqrtDiscr_ne_top K),one_pow,one_mul,ENNReal.inv_mul_cancel hc hct]
  apply (centralizerBandVolume_cover ν hb).trans
  calc
    _ = d^(2*n+1) * c⁻¹ * ((d⁻¹ ^ (2*n+1) * c) * ν (centralizerRegion K b)) := by
      rw [← mul_assoc,hk,one_mul]
    _ ≤ d^(2*n+1) * c⁻¹ * (2 * centralizerW K n * (2^(3*Module.finrank ℚ K+1))^(n+1)) := by
      apply mul_le_mul_right
      exact (mul_le_mul_left (mul_le_mul_right (primitiveFinite_mass K (n+1) (by omega)).1 _) _).trans hbnd
    _ = _ := by
      unfold centralizerStep c primitiveLowerConstant d
      rw [NumberField.RingOfIntegers.rank]
      ring

def centralizerConstant (k n : ℕ) := ∏ j ∈ Finset.range n, centralizerStep k (j+1)

theorem centralizerConstant_ne_top (k n : ℕ) : centralizerConstant k n ≠ ∞ :=
  ENNReal.prod_ne_top (fun _ _ => centralizerStep_ne_top _ _)

theorem centralizer_unit_bound (K : Type*) [Field K] [NumberField K]
    (he : ∀ j, 1 ≤ j → ColumnRatio K j) (n : ℕ) :
    centralizerW K (n+1) ≤ centralizerConstant (Module.finrank ℚ K) n *
      adelicSqrtDiscr K ^ ((n+1)^2 - 1) * centralizerW K 1 := by
  induction n with
  | zero => simp [centralizerConstant]
  | succ n ih =>
    apply (centralizer_recurrence_normalized K (Nat.succ_pos n) (he _ (Nat.succ_pos n))).trans
    apply (mul_le_mul_right ih _).trans
    have hexp : (n+1+1)^2 - 1 = (2*(n+1)+1) + ((n+1)^2 - 1) := by
      have hh : (n+1+1)^2 = (2*(n+1)+1) + (n+1)^2 := by ring
      have hh' : 1 ≤ (n+1)^2 := by exact Nat.one_le_pow _ _ (by omega)
      omega
    unfold centralizerConstant
    rw [Finset.prod_range_succ,hexp,pow_add]
    exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)
end
end Matrices
