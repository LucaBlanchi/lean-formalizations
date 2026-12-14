module

public import AiMath.QuantumTailUniformGates

@[expose] public section

namespace AiMath.Quantum

/-- The nonasymptotic lower half of Main1 for L≥512, uniformly even when
L grows faster than n. The constant is intentionally not optimized. -/
theorem quantumThreshold_uniform_large_lower {n : ℕ} {L : ℝ}
    (hn : 256≤n) (hL : 512≤L) :
    (n:ℝ)/2+(1/64:ℝ)*min (n:ℝ) (Real.sqrt ((n:ℝ)*L)) ≤
      (quantumThreshold n (Real.exp (-L)):ℝ) := by
  have hnR : (256:ℝ)≤n := by exact_mod_cast hn
  have hnP : (0:ℝ)<n := by linarith
  have hLP : 0≤L := by linarith
  let r := Real.sqrt ((n:ℝ)*L)
  let d := min (n:ℝ) r/64
  let q := ⌊(n:ℝ)/2+d⌋₊
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=(n:ℝ)*L := Real.sq_sqrt (mul_nonneg hnP.le hLP)
  have hr256 : (256:ℝ)≤r := by
    apply (Real.le_sqrt (by norm_num) (mul_nonneg hnP.le hLP)).mpr
    nlinarith
  have hd0 : 0≤d := by dsimp [d]; positivity
  have hd4 : 4≤d := by dsimp [d]; have := le_min hnR hr256; linarith
  have hdn : d≤(n:ℝ)/64 := by dsimp [d]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdr : d≤r/64 := by dsimp [d]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hqlo := Nat.lt_floor_add_one ((n:ℝ)/2+d)
  have hqhi := Nat.floor_le (show 0≤(n:ℝ)/2+d by positivity)
  change (n:ℝ)/2+d<(q:ℝ)+1 at hqlo
  change (q:ℝ)≤(n:ℝ)/2+d at hqhi
  have hqhalf : (n:ℝ)/2≤q := by linarith
  have hqmax : (q:ℝ)≤5*(n:ℝ)/8 := by linarith
  have hdelta : ((q:ℝ)-(n:ℝ)/2)^2≤(n:ℝ)*L/4096 := by
    have hs := pow_le_pow_left₀ (show 0≤(q:ℝ)-(n:ℝ)/2 by linarith)
      (show (q:ℝ)-(n:ℝ)/2≤r/64 by linarith) 2
    rw [div_pow,hr2] at hs
    norm_num at hs
    exact hs
  have hdiv : ((q:ℝ)-(n:ℝ)/2)^2/(n:ℝ)≤L/4096 := by
    apply (div_le_iff₀ hnP).mpr
    nlinarith [hdelta]
  have hlog32 : Real.log 32≤31 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    norm_num at this ⊢
    exact this
  have hgate : Real.log 32+130*(1+((q:ℝ)-(n:ℝ)/2)^2/n)<L := by nlinarith
  have hqM := quantumThreshold_gt_of_log_budget hn hqhalf hqmax hgate
  have hqMR : (q:ℝ)+1≤(quantumThreshold n (Real.exp (-L)):ℝ) := by exact_mod_cast hqM
  change (n:ℝ)/2+(1/64:ℝ)*min (n:ℝ) r≤_
  dsimp [d] at hqlo
  linarith

/-- A matching uniform upper bound, including the saturated L≫n range. -/
theorem quantumThreshold_uniform_upper {n : ℕ} {L : ℝ}
    (hn : 1≤n) (hL : 1≤L) :
    (quantumThreshold n (Real.exp (-L)):ℝ) ≤
      (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*L)) := by
  have hnP : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hLP : 0≤L := by linarith
  let r := Real.sqrt ((n:ℝ)*L)
  let q := ⌈(n:ℝ)/2+r⌉₊
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=(n:ℝ)*L := Real.sq_sqrt (mul_nonneg hnP.le hLP)
  have hr1 : (1:ℝ)≤r := by
    apply (Real.le_sqrt (by norm_num) (mul_nonneg hnP.le hLP)).mpr
    nlinarith
  have hqlo := Nat.le_ceil ((n:ℝ)/2+r)
  have hqhi := Nat.ceil_lt_add_one (show 0≤(n:ℝ)/2+r by positivity)
  change (n:ℝ)/2+r≤(q:ℝ) at hqlo
  change (q:ℝ)<(n:ℝ)/2+r+1 at hqhi
  have hsq := pow_le_pow_left₀ hr0 (show r≤(q:ℝ)-(n:ℝ)/2 by linarith) 2
  have hgate : L≤2*((q:ℝ)-(n:ℝ)/2)^2/n := by
    apply (le_div_iff₀ hnP).mpr
    nlinarith
  have hM := quantumThreshold_le_of_log_budget (by omega : 0<n) (by linarith) hgate
  have hMR : (quantumThreshold n (Real.exp (-L)):ℝ)≤q := by exact_mod_cast hM
  have hfullR : (quantumThreshold n (Real.exp (-L)):ℝ)≤n := by
    exact_mod_cast quantumThreshold_le_full n (Real.exp (-L)) (Real.exp_pos _).le
  change (quantumThreshold n (Real.exp (-L)):ℝ)≤(n:ℝ)/2+2*min (n:ℝ) r
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),add_min]
  exact le_min (by linarith) (by linarith)

#print axioms quantumThreshold_uniform_large_lower
#print axioms quantumThreshold_uniform_upper
end AiMath.Quantum
