module

public import AiMath.QuantumHammingParameterAsymptotic
public import AiMath.QuantumHammingDimensionGeometry
public import AiMath.QuantumHammingPacketGeometry

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

/-- The layer ceiling fits the true minority wall once the whole initial
packet has six widths of clearance. The oracle input occurs only in this
analysis bound, not in the known choice of layer cap. -/
theorem preparationLayerCeil_le_minority {n : ℕ} (x : Cube n)
    {ell : ℝ} (hell : 1≤ell)
    (hwall : 6*ell≤((n:ℝ)-|radialBias x|)/2) :
    Nat.ceil (2*ell)≤min (colorSet x false).card (colorSet x true).card := by
  have hceil:=Nat.ceil_lt_add_one (by linarith : 0≤2*ell)
  have hR : (Nat.ceil (2*ell):ℝ)≤
      ((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ) := by
    rw [radialMinority_eq_wall]
    linarith
  exact_mod_cast hR

/-- All dimensional thresholds are chosen after alpha and L, uniformly in
the stored estimate D. In particular no asymptotic constant is selected
after the dimension or the coarse output label. -/
theorem eventual_uniform_packet_parameters {alpha L : ℝ}
    (ha : 0<alpha) (ha1 : alpha≤1) (hL : 4≤L) :
    ∀ᶠ n:ℕ in atTop,∀D:ℝ,
      4*(cubeScale n)^2≤D→D≤(1-alpha)*(n:ℝ)→
      max L (8/alpha)≤cubeScale n ∧
      6*packetWidth L (cubeScale n) D≤alpha*(n:ℝ)/2 ∧
      8≤packetWidth L (cubeScale n) D ∧
      2*packetWidth L (cubeScale n) D<(n:ℝ)+1 ∧
      Nat.ceil (2*packetWidth L (cubeScale n) D)≤n ∧
      16/(alpha*cubeScale n)≤alpha/8 := by
  have hs : ∀ᶠ n:ℕ in atTop,max (max L (8/alpha)) (max 1 (128/alpha^2))≤cubeScale n :=
    (tendsto_atTop.1 tendsto_cubeScale) _
  have hwidth : ∀ᶠ n:ℕ in atTop,
      packetWidth L (cubeScale n) (n:ℝ)/(n:ℝ)<alpha/12 :=
    (tendsto_order.1 (tendsto_packetWidth_over_dimension L)).2 _ (by positivity)
  filter_upwards [hs,hwidth,eventually_ge_atTop (1:ℕ)] with n hs hnwidth hn
  intro D hD hDn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsL : L≤cubeScale n := le_trans (le_trans (le_max_left L _) (le_max_left _ _)) hs
  have hs1 : 1≤cubeScale n := le_trans (le_trans (le_max_left 1 _) (le_max_right _ _)) hs
  have hsEta : 128/alpha^2≤cubeScale n :=
    le_trans (le_trans (le_max_right 1 _) (le_max_right _ _)) hs
  have hDle : D≤(n:ℝ) := by nlinarith
  have hellUpper : packetWidth L (cubeScale n) D≤packetWidth L (cubeScale n) (n:ℝ) :=
    packetWidth_upper (s:=cubeScale n) (by linarith : 0≤L) hDle
  have hsmall : 6*packetWidth L (cubeScale n) D≤alpha*(n:ℝ)/2 := by
    have hw := (div_lt_iff₀ hnR).1 hnwidth
    nlinarith
  have hellLower:=packetWidth_ge_cubeScale (s:=cubeScale n) (D:=D) (by linarith : 0≤L)
  have hell8 : 8≤packetWidth L (cubeScale n) D := by
    have hLs : (4:ℝ)*4≤L*cubeScale n :=
      mul_le_mul hL (hL.trans hsL) (by norm_num) (by linarith)
    linarith
  have hellDim : 2*packetWidth L (cubeScale n) D≤(n:ℝ) := by nlinarith
  have hEta128 : 128≤cubeScale n*alpha^2 :=
    (div_le_iff₀ (sq_pos_of_pos ha)).1 hsEta
  have hEta : 16/(alpha*cubeScale n)≤alpha/8 := by
    apply (div_le_iff₀ (mul_pos ha (by linarith : 0<cubeScale n))).2
    nlinarith
  exact ⟨le_trans (le_max_left _ _) hs,hsmall,hell8,by linarith,
    Nat.ceil_le.2 hellDim,hEta⟩

 theorem packet_parameters_minority {n : ℕ} (x : Cube n) {alpha ell D : ℝ}
    (hD : |radialBias x|≤D) (hDn : D≤(1-alpha)*(n:ℝ))
    (hell : 1≤ell) (hsmall : 6*ell≤alpha*(n:ℝ)/2) :
    Nat.ceil (2*ell)≤min (colorSet x false).card (colorSet x true).card := by
  apply preparationLayerCeil_le_minority x hell
  nlinarith

#print axioms eventual_uniform_packet_parameters
#print axioms packet_parameters_minority
end
end AiMath.Quantum.Hamming
