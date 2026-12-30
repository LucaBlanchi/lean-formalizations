module
public import Proofs.Raj.Independent

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsFiniteMeasure μ] {N : ℕ} {e : ℝ}

def weighted (μ : Measure Torus) (f : Torus → ℂ) (n : ℤ) := ∫ x, f x * fourier n x ∂μ

lemma Wint (f : C(Torus,ℂ)) (n : ℤ) : Integrable (fun x => f x * fourier n x) μ :=
  (f.continuous.mul (fourier n).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma span_decay (hd : Fades μ) (f : C(Torus,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier 1))) :
    Tendsto (weighted μ f) cofinite (𝓝 0) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    have H := (tendsto_zero_iff_norm_tendsto_zero.mpr hd).comp
      (show Injective (fun n : ℤ => k+n) from add_right_injective k).tendsto_cofinite
    exact H.congr fun n => integral_congr_ae (ae_of_all _ fun _ => fourier_add)
  | zero => unfold weighted; simp
  | add f g _ _ hf hg =>
    unfold weighted at *
    simpa [add_mul,-fourier_apply,integral_add (Wint (μ:=μ) f _) (Wint (μ:=μ) g _)] using hf.add hg
  | smul a f _ hf =>
    unfold weighted at *
    simpa [mul_assoc,smul_eq_mul,integral_const_mul] using hf.const_mul a

lemma approx {f : Torus → ℂ} (hf : Integrable f μ) (he : 0 < e) :
    ∃ g ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      (∫ x, ‖f x - g x‖ ∂μ) < e := by
  let L := ContinuousMap.toLp (E:=ℂ) 1 μ ℂ
  let A := Submodule.span ℂ (Set.range (@fourier 1))
  have top : (A.map L.toLinearMap).topologicalClosure = ⊤ :=
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp : (1:ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
      span_fourier_closure_eq_top
  have H : hf.toL1 f ∈ (A.map L.toLinearMap).topologicalClosure := by rw [top]; trivial
  obtain ⟨y,⟨g,hg,rfl⟩,h⟩ := Metric.mem_closure_iff.mp H e he
  refine ⟨g,hg,?_⟩
  change dist (hf.toL1 f) (L g) < e at h
  rw [dist_eq_norm,L1.norm_eq_integral_norm] at h
  apply lt_of_eq_of_lt _ h
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) (L g),hf.coeFn_toL1,
    ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℂ) μ g] with x hx hx' hx''
  change _ = ‖(hf.toL1 f - L g) x‖
  rw [hx,Pi.sub_apply,hx', show L g x = g x from hx'']

end SpectralMultiplicity.Raj
