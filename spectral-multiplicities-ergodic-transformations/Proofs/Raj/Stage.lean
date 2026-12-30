module
public import Proofs.Raj.Choice
public import Proofs.Raj.Balls

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

def Fades (μ : Measure Torus) := Tendsto (fun n => ‖coeff μ n‖) cofinite (𝓝 0)

lemma fades_smooth {N : ℕ} (s : Fin N → Torus) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Fades (smooth s r) := by
  have t : Tendsto (fun z : ℤ => |(z:ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs,Function.comp_def] using
      tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Int.isClosedEmbedding_coe_real
  have h := (t.atTop_mul_const (show 0 < r^2 by positivity)).inv_tendsto_atTop
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  simpa only [Pi.inv_apply,one_div,norm_norm] using coeff_high s hr hr' hn

structure Stage where
  μ : Measure Torus
  prob : IsProbabilityMeasure μ
  dom : ∃ C : ℝ, 0 < C ∧ μ ≤ ENNReal.ofReal C • haar
  K : Set Torus
  closed : IsClosed K
  inside : ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂μ, closedBall x d ⊆ K
  fades : Fades μ

attribute [instance] Stage.prob

def init : Stage :=
  let s : Fin 1 → Torus := fun _ => 0
  ⟨smooth s 1,smooth_prob s (by decide) one_pos le_rfl,smooth_bound s 1,
    Set.univ,isClosed_univ,⟨1,one_pos,ae_of_all _ fun _ => Set.subset_univ _⟩,
    fades_smooth s one_pos le_rfl⟩

lemma advance (S : Stage) {k : ℕ} (a : Fin k → ℤ) (i : Fin k) (ha : a i ≠ 0)
    (t : Torus) {b e : ℝ} (hb : 0 < b) (he : 0 < e) :
    ∃ T : Stage, T.K ⊆ S.K ∧ Clear a t b T.K ∧
      ∀ n, ‖coeff T.μ n‖ ≤ ‖coeff S.μ n‖ + 2*e := by
  obtain ⟨C,hC,h⟩ := S.dom
  obtain ⟨d,hd,hx⟩ := S.inside
  have t0 : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ha0 := shear_pos a
  obtain ⟨N,hN,heN,hbN,hdN,hCN,hf⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and ((t0.eventually (gt_mem_nhds he)).and
      ((t0.eventually (gt_mem_nhds (show 0 < b/4 by positivity))).and
      ((t0.eventually (gt_mem_nhds (show 0 < d/2 by positivity))).and
      ((t0.eventually (gt_mem_nhds (show 0 < 1/(8*C*shear a) by positivity))).and
      ((decay (2*(k+1)+1) he).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))))))).exists
  let r := ((N:ℝ)^(k+1))⁻¹
  have hp : (0:ℝ) < N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/(N:ℝ) := by
    rw [one_div]
    exact inv_anti₀ hp (le_self_pow₀ h1 (by omega))
  have hr1 : r ≤ 1 := hr'.trans (one_div_le_one_div_of_le one_pos h1 |>.trans (by norm_num))
  have small : (N:ℝ)^k * (C*(2*(2*r*shear a))) < 1/2 := by
    unfold r
    rw [pow_succ]
    field_simp at hCN ⊢
    linarith
  obtain ⟨s,hs,hb',hs'⟩ := sample_good h hC (by positivity) a i ha t hN he _ small hf hx
  refine ⟨⟨_,smooth_prob s hN hr hr1,smooth_bound s r,patch s r,
    isClosed_iUnion_of_finite fun _ => isClosed_closedBall,
    ⟨r,hr,carries_patch s r⟩,fades_smooth s hr hr1⟩,?_,
    patch_clear a t hr (by linarith) s hs',high k s hN heN.le hb'⟩
  intro x hv
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hv
  exact hs l (mem_closedBall.mpr ((mem_closedBall.mp hl).trans (by linarith)))

end SpectralMultiplicity.Raj
