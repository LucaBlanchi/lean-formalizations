module

public import AiMath.QuantumHammingPacketWidth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def cubeScale (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

theorem cubeScale_pos {n : ℕ} (hn : 0<n) : 0<cubeScale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem cubeScale_cubed (n : ℕ) : (cubeScale n)^3=(n:ℝ) := by
  rw [cubeScale,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

theorem tendsto_cubeScale : Tendsto cubeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop

theorem tendsto_log_over_cubeScale :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)/cubeScale n) atTop (𝓝 0) := by
  exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

/-- Uniform packet-preparation deficits are proportional to width/s^2.
The worst width among D≤n still makes this ratio vanish. -/
theorem tendsto_packetWidth_over_cubeScale_sq (L : ℝ) :
    Tendsto (fun n : ℕ => packetWidth L (cubeScale n) (n:ℝ)/(cubeScale n)^2)
      atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hN
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp hN
  have hh := (h1.add h2).const_mul L
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  dsimp only [packetWidth,cubeScale]
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hnR.le]
  rw [mul_div_assoc,add_div,←Real.rpow_sub hnR,←Real.rpow_sub hnR]
  norm_num

/-- The complete packet remains far below the initial minority wall for
every D≤n, once the fixed constants are chosen. -/
theorem tendsto_packetWidth_over_dimension (L : ℝ) :
    Tendsto (fun n : ℕ => packetWidth L (cubeScale n) (n:ℝ)/(n:ℝ))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hN
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  have hh := (h1.add h2).const_mul L
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hdiv (r : ℝ) : (n:ℝ)^r/(n:ℝ)=(n:ℝ)^(r-1) := by
    rw [Real.rpow_sub hnR,Real.rpow_one]
  dsimp only [packetWidth,cubeScale]
  rw [Real.sqrt_eq_rpow,mul_div_assoc,add_div]
  rw [hdiv,hdiv]
  norm_num

#print axioms cubeScale_cubed
#print axioms tendsto_log_over_cubeScale
#print axioms tendsto_packetWidth_over_cubeScale_sq
#print axioms tendsto_packetWidth_over_dimension
end
end AiMath.Quantum.Hamming
