module

public import AiMath.QuantumTailRough
public import AiMath.QuantumTailChernoff

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

theorem binomialTail_pos {n q : ℕ} (hqn : q<n) : 0<binomialTail n q := by
  rw [binomialTail_eq_sum]
  let k : Fin (n+1) := ⟨n,by omega⟩
  have h := Finset.single_le_sum
    (f:=fun k : Fin (n+1) => if q<k.val then (n.choose k.val:ℝ)/(2:ℝ)^n else 0)
    (fun _ _ => by positivity) (Finset.mem_univ k)
  have he : (if q<k.val then (n.choose k.val:ℝ)/(2:ℝ)^n else 0) = 1/(2:ℝ)^n := by
    simp [k,hqn]
  rw [he] at h
  exact lt_of_lt_of_le (by positivity) h

theorem binomialTail_log_upper {n q : ℕ} (hn : 0<n) (hq : (n:ℝ)/2≤q) (hqn : q<n) :
    Real.log (binomialTail n q)≤-(n:ℝ)*binomialRate ((q:ℝ)/(n:ℝ)) := by
  have h := Real.log_le_log (binomialTail_pos hqn) (binomialTail_chernoff hn hq hqn)
  simpa only [Real.log_exp] using h

theorem binomialTail_log_lower {n q : ℕ} (hn : 0<n) (hq : (n:ℝ)/2≤q)
    (hp1 : tiltedParameter n q<1) :
    Real.log (3/4:ℝ)-(n:ℝ)*binomialRate (tiltedParameter n q)-
      Real.sqrt n*Real.log (tiltedParameter n q/(1-tiltedParameter n q)) ≤
      Real.log (binomialTail n q) := by
  have h := Real.log_le_log (show (0:ℝ)<(3/4)*Real.exp
      (-(n:ℝ)*binomialRate (tiltedParameter n q)-
        Real.sqrt n*Real.log (tiltedParameter n q/(1-tiltedParameter n q))) by positivity)
    (binomialTail_shifted_tilt_lower hn hq hp1)
  rw [Real.log_mul (by norm_num : (3/4:ℝ)≠0) (Real.exp_ne_zero _), Real.log_exp] at h
  linarith

/-- The logarithmic estimate in §1 with an absolute constant 65. -/
theorem binomialTail_neg_log_le {n q : ℕ} (hn : 256≤n)
    (hq : (n:ℝ)/2≤q) (hqu : (q:ℝ)≤5*(n:ℝ)/8) :
    -Real.log (binomialTail n q) ≤ 65*(1+((q:ℝ)-(n:ℝ)/2)^2/n) := by
  have h := Real.log_le_log (show (0:ℝ)<(3/4)*Real.exp
      (-64*(1+((q:ℝ)-(n:ℝ)/2)^2/n)) by positivity) (binomialTail_rough_lower hn hq hqu)
  rw [Real.log_mul (by norm_num : (3/4:ℝ)≠0) (Real.exp_ne_zero _), Real.log_exp] at h
  have hlog : -(1:ℝ)≤Real.log (3/4:ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
    have he : (3/4:ℝ)=(4/3:ℝ)⁻¹ := by norm_num
    rw [he, Real.log_inv]
    linarith
  have hnon : 0≤((q:ℝ)-(n:ℝ)/2)^2/(n:ℝ) := by positivity
  linarith

#print axioms binomialTail_neg_log_le
end AiMath.Quantum
