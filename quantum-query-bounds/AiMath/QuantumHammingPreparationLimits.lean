module

public import AiMath.QuantumHammingParameterAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

/-- Worst-label preparation deficit, with alpha and L fixed before n. -/
def uniformPreparationCap (n : ℕ) (alpha L : ℝ) : ℝ :=
  (1024*Real.pi^2/alpha^4)*(2*packetWidth L (cubeScale n) (n:ℝ)+1)/(cubeScale n)^2

def uniformCoinCap (n : ℕ) (alpha : ℝ) : ℝ :=(8+24/alpha)/cubeScale n

 theorem tendsto_uniformPreparationCap (alpha L : ℝ) :
    Tendsto (fun n=>uniformPreparationCap n alpha L) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n:ℕ=>(1:ℝ)/(cubeScale n)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp tendsto_cubeScale)
  have h : Tendsto (fun n:ℕ=>(1024*Real.pi^2/alpha^4)*
      (2*(packetWidth L (cubeScale n) (n:ℝ)/(cubeScale n)^2)+1/(cubeScale n)^2))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (((tendsto_packetWidth_over_cubeScale_sq L).const_mul 2).add hinv).const_mul
        (1024*Real.pi^2/alpha^4)
  apply h.congr
  intro n
  unfold uniformPreparationCap
  ring

 theorem tendsto_uniformCoinCap (alpha : ℝ) :
    Tendsto (fun n=>uniformCoinCap n alpha) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_cubeScale

 theorem uniformCoinCap_eq_expanded (n : ℕ) (alpha : ℝ) :
    uniformCoinCap n alpha=8/cubeScale n+24/(alpha*cubeScale n) := by
  unfold uniformCoinCap
  rw [add_div,div_mul_eq_div_div]

 theorem preparationError_le_uniformCap {n R : ℕ} {alpha L D : ℝ}
    (ha : 0<alpha) (hL : 0≤L) (hs : 0<cubeScale n) (hD : D≤(n:ℝ))
    (hR : R≤Nat.ceil (2*packetWidth L (cubeScale n) D)) :
    1024*(R:ℝ)*Real.pi^2/(alpha^4*(cubeScale n)^2)≤uniformPreparationCap n alpha L := by
  have hell : 0≤packetWidth L (cubeScale n) D := by unfold packetWidth; positivity
  have hceil:=Nat.ceil_lt_add_one (show 0≤2*packetWidth L (cubeScale n) D by positivity)
  have hRR : (R:ℝ)≤(Nat.ceil (2*packetWidth L (cubeScale n) D):ℝ) :=by exact_mod_cast hR
  have hwidth : packetWidth L (cubeScale n) D≤packetWidth L (cubeScale n) (n:ℝ) :=
    packetWidth_upper (s:=cubeScale n) hL hD
  have hnum : (R:ℝ)≤2*packetWidth L (cubeScale n) (n:ℝ)+1 :=by linarith
  let k:=1024*Real.pi^2/(alpha^4*(cubeScale n)^2)
  have hk : 0≤k :=by unfold k; positivity
  calc
    _=k*(R:ℝ) :=by unfold k; ring
    _≤k*(2*packetWidth L (cubeScale n) (n:ℝ)+1) :=mul_le_mul_of_nonneg_left hnum hk
    _=uniformPreparationCap n alpha L :=by
      unfold k uniformPreparationCap
      field_simp [ha.ne',hs.ne'] <;>ring

/-- The dimensional threshold may depend on fixed alpha,L and epsilon,
but not on D, the input, or any subsequently chosen coarse output label. -/
theorem eventual_preparation_caps (alpha L : ℝ) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ n:ℕ in atTop,uniformPreparationCap n alpha L≤eps^2 ∧
      uniformCoinCap n alpha≤eps := by
  have hp :=(tendsto_order.1 (tendsto_uniformPreparationCap alpha L)).2 (eps^2) (by positivity)
  have hc :=(tendsto_order.1 (tendsto_uniformCoinCap alpha)).2 eps heps
  filter_upwards [hp,hc] with n hn hc
  exact ⟨hn.le,hc.le⟩

 theorem eventual_uniform_preparation_errors {alpha L eps : ℝ}
    (ha : 0<alpha) (hL : 0≤L) (heps : 0<eps) :
    ∀ᶠ n:ℕ in atTop,∀D:ℝ,D≤(n:ℝ)→
      1024*(Nat.ceil (2*packetWidth L (cubeScale n) D):ℝ)*Real.pi^2/
        (alpha^4*(cubeScale n)^2)≤eps^2 ∧
      8/cubeScale n+24/(alpha*cubeScale n)≤eps := by
  filter_upwards [eventual_preparation_caps alpha L heps,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro D hD
  have hs:=cubeScale_pos (show 0<n by omega)
  exact ⟨(preparationError_le_uniformCap ha hL hs hD le_rfl).trans hn.1,
    (uniformCoinCap_eq_expanded n alpha) ▸ hn.2⟩

#print axioms tendsto_uniformPreparationCap
#print axioms tendsto_uniformCoinCap
#print axioms preparationError_le_uniformCap
#print axioms eventual_uniform_preparation_errors
end
end AiMath.Quantum.Hamming
