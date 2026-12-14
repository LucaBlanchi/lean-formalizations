module

public import AiMath.QuantumBentBudget
public import AiMath.QuantumTailUnrestricted

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The fixed-error property of Hamming-weight recovery used in the separation.
Its unconditional construction is in QuantumHammingFinalAdaptiveUpper. -/
def FixedErrorCubeRootUpperBound (f : (n : ℕ) → Cube n → Bool) : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C B : ℝ, 0≤C ∧ 0≤B ∧
    ∀ᶠ n : ℕ in atTop,
      quantumError n ⌈(n:ℝ)/2+C*(n:ℝ)^(1/3:ℝ)+B⌉₊ (f n)≤ε

/-- Every fixed cube-root overhead, with arbitrary fixed constants, fits
inside the explicit n^(5/12) budget eventually, including both roundings. -/
theorem cubeRootBudget_le_bentSeparationBudget {C B : ℝ} (hC : 0≤C) (hB : 0≤B) :
    ∀ᶠ n : ℕ in atTop,
      ⌈(n:ℝ)/2+C*(n:ℝ)^(1/3:ℝ)+B⌉₊≤bentSeparationBudget n := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/(n:ℝ)^(5/12:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/12)).comp hN
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [←Real.rpow_sub hnR]
    norm_num
  have hbig : Tendsto (fun n : ℕ => (n:ℝ)^(5/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/12)).comp hN
  have hconst : Tendsto (fun n : ℕ => (B+2)/(n:ℝ)^(5/12:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hbig
  have hratio : Tendsto (fun n : ℕ => (C*(n:ℝ)^(1/3:ℝ)+B+2)/(n:ℝ)^(5/12:ℝ)) atTop (𝓝 0) := by
    have h := (hsmall.const_mul C).add hconst
    simp only [mul_zero,zero_add] at h
    apply h.congr
    intro n
    ring
  have hless := (tendsto_order.mp hratio).2 1 (by norm_num)
  filter_upwards [hless,eventually_ge_atTop (1:ℕ)] with n hn hn0
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(n:ℝ)^(5/12:ℝ) := Real.rpow_pos_of_pos hnR _
  have hbudget := (div_lt_iff₀ hp).mp hn
  have hceil := Nat.ceil_lt_add_one
    (show 0≤(n:ℝ)/2+C*(n:ℝ)^(1/3:ℝ)+B by positivity)
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)/2+(n:ℝ)^(5/12:ℝ))
  have hreal : (⌈(n:ℝ)/2+C*(n:ℝ)^(1/3:ℝ)+B⌉₊:ℝ)≤(bentSeparationBudget n:ℝ) := by
    change _≤(⌊(n:ℝ)/2+(n:ℝ)^(5/12:ℝ)⌋₊:ℝ)
    linarith
  exact_mod_cast hreal

/-- A fixed-error upper bound at every fixed ε suffices for error tending
to zero. No uniform dependence of Cε or Bε on ε is assumed. The unconditional instance is proved in
QuantumHammingFinalAdaptiveUpper and applied in QuantumHammingSeparation. -/
theorem quantumError_tendsto_zero_of_cubeRootUpperBound
    (f : (n : ℕ) → Cube n → Bool) (hfixed : FixedErrorCubeRootUpperBound f) :
    Tendsto (fun n => quantumError n (bentSeparationBudget n) (f n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (quantumError_nonneg n _ _))
  · intro b hb
    let ε := min (b/2) (1/4:ℝ)
    have hε : 0<ε := lt_min (by positivity) (by norm_num)
    have hεhalf : ε<1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεb : ε<b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨C,B,hC,hB,herr⟩ := hfixed ε hε hεhalf
    filter_upwards [herr,cubeRootBudget_le_bentSeparationBudget hC hB] with n hn hbudget
    exact ((quantumError_antitone n (f n) hbudget).trans hn).trans_lt hεb

#print axioms cubeRootBudget_le_bentSeparationBudget
#print axioms quantumError_tendsto_zero_of_cubeRootUpperBound
end AiMath.Quantum
