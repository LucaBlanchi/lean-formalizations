module
public import Proofs.Powers
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

open ProbabilityTheory

def iid (μ : Measure Torus) (N : ℕ) := Measure.pi (fun _ : Fin N => μ)
variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ}

instance : IsProbabilityMeasure (iid μ N) := by unfold iid; infer_instance

lemma conc (f : Torus → ℝ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) (hN : 0 < N)
    {e : ℝ} (he : 0 < e) :
    (iid μ N).real {s | e*N ≤ ∑ i, f (s i) - (N:ℝ)*(∫ x, f x ∂μ)} ≤
      Real.exp (-(e^2/2)*N) := by
  let X (i : Fin N) (s : Fin N → Torus) := f (s i)
  have ind : iIndepFun X (iid μ N) := iIndepFun_pi (X:=fun _ => f) (fun _ => hf.aemeasurable)
  have hs (i : Fin N) : HasSubgaussianMGF (fun s => X i s - (∫ x, f x ∂μ)) 1 (iid μ N) := by
    have mp : MeasurePreserving (fun s : Fin N → Torus => s i) (iid μ N) μ :=
      measurePreserving_eval _ i
    have eq : ∫ s, X i s ∂iid μ N = ∫ x, f x ∂μ := by
      conv => rhs; rw [← mp.map_eq,integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
    have h := hasSubgaussianMGF_of_mem_Icc (X:=X i) (μ:=iid μ N)
      (a:= -1) (b:=1) (hf.measurable.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun s => abs_le.mp (hf' (s i)))
    rw [eq] at h
    convert h using 1
    norm_num
  have hc : iIndepFun (fun i s => X i s - (∫ x, f x ∂μ)) (iid μ N) :=
    ind.comp (fun _ t => t - (∫ x, f x ∂μ)) (fun _ => by fun_prop)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hc
    (c:=fun _ => 1) (s:=univ) (fun i _ => hs i) (ε:=e*N) (by positivity)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_natCast,mul_one] at h
  convert h using 2
  field_simp

end SpectralMultiplicity.Raj
