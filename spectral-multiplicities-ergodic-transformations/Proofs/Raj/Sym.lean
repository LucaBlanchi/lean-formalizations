module
public import Proofs.Raj.Law

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev Z := Torus × Bool

def tag (b : Bool) (x : Torus) : Z := (x,b)
def angle (x : Z) := sign x.2 • x.1

@[fun_prop] lemma tag_cont (b : Bool) : Continuous (tag b) := by unfold tag; fun_prop
@[fun_prop] lemma angle_cont : Continuous angle := by
  apply continuous_prod_of_discrete_right.mpr
  intro b
  exact continuous_id.zsmul (sign b)

def sym (ρ : Measure Torus) := (2:ℝ≥0∞)⁻¹ • (ρ.map (tag true) + ρ.map (tag false))

instance sym_prob : IsProbabilityMeasure (sym ρ) := by
  constructor
  simp [sym,Measure.map_apply (tag_cont _).measurable]
  rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by simp)]

omit [IsProbabilityMeasure ρ] in
lemma sym_ae {p : Torus → Prop} (hp : ∀ᵐ x ∂ρ, p x) : ∀ᵐ z ∂sym ρ, p z.1 := by
  apply ae_smul_measure
  apply ae_add_measure_iff.mpr
  have aux (b : Bool) : ∀ᵐ z ∂ρ.map (tag b), p z.1 := by
    rw [ae_iff,((tag_cont b).measurable.measurableEmbedding (show Injective (tag b) from fun _ _ e => congrArg Prod.fst e)).map_apply]
    exact ae_iff.mp hp
  exact ⟨aux true,aux false⟩

lemma sym_int (f : C(Torus,ℂ)) :
    (∫ z, f (angle z) ∂sym ρ) =
      (1/2:ℂ) * ((∫ x, f x ∂ρ) + ∫ x, f (-x) ∂ρ) := by
  let g := f.comp (⟨angle,angle_cont⟩ : C(Z,Torus))
  change (∫ z, g z ∂sym ρ) = _
  rw [sym,integral_smul_measure,integral_add_measure (ci _ g) (ci _ g),
    integral_map (tag_cont true).measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (tag_cont false).measurable.aemeasurable g.continuous.aestronglyMeasurable]
  simp [g,angle,tag,sign,Complex.real_smul,one_div,mul_add]

lemma pair_integral (a b : Word) :
    (∫ z, b.poly (angle z) * conj (a.poly (angle z)) ∂sym ρ) =
        (⟪vec ρ a,vec ρ b⟫ : ℂ) := by
  let f := b.poly * Star.star a.poly
  have h : (∫ x, f (-x) ∂ρ) = conj (∫ x, f x ∂ρ) := by
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp [f,poly_conj]
  rw [show (fun z => b.poly (angle z) * conj (a.poly (angle z))) = (fun z => f (angle z)) from rfl,
    sym_int,h,vec,vec,L2.inner_def]
  have hi : ((∫ x, f x ∂ρ).re : ℂ) = (1/2:ℂ) * ((∫ x, f x ∂ρ) + conj (∫ x, f x ∂ρ)) := by
    rw [Complex.re_eq_add_conj]
    ring
  have er : (∫ x, (f x).re ∂ρ) = (∫ x, f x ∂ρ).re := integral_re (ci _ f)
  rw [← hi,← er]
  congr 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ρ a.poly,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ρ b.poly] with x hx hy
  rw [hx,hy]
  simp [f,mul_comm]

end SpectralMultiplicity.Raj
