module

public import AiMath.QuantumTailUnrestricted

@[expose] public section

namespace AiMath.Quantum

/-- A finite lower threshold gate, uniform in the requested logarithmic error.
This is the actual physical optimum, not an abstract envelope premise. -/
theorem quantumThreshold_gt_of_log_budget {n q : ℕ} {L : ℝ}
    (hn : 256≤n) (hq : (n:ℝ)/2≤q) (hqu : (q:ℝ)≤5*(n:ℝ)/8)
    (hL : Real.log 32+130*(1+((q:ℝ)-(n:ℝ)/2)^2/n)<L) :
    q<quantumThreshold n (Real.exp (-L)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hqn : q<n := by
    have : (q:ℝ)<n := by linarith
    exact_mod_cast this
  have hg := binomialTail_pos hqn
  have hlog := binomialTail_neg_log_le hn hq hqu
  have hlo := worstQuantumError_ge_binomialTail_sq n q
  have he : Real.exp (-L)<(binomialTail n q)^2/32 := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mp
    rw [Real.log_div (pow_ne_zero _ hg.ne') (by norm_num : (32:ℝ)≠0),Real.log_pow]
    norm_num at ⊢
    nlinarith
  have hne : {r : ℕ | worstQuantumError n r≤Real.exp (-L)}.Nonempty :=
    ⟨n,(worstQuantumError_full n).le.trans (Real.exp_pos _).le⟩
  exact lt_errorProfileThreshold worstQuantumError n q _ hne (worstQuantumError_antitone n)
    (he.trans_le hlo)

/-- A finite upper threshold gate from the actual oracle-interrogation bound. -/
theorem quantumThreshold_le_of_log_budget {n q : ℕ} {L : ℝ}
    (hn : 0<n) (hq : (n:ℝ)/2≤q)
    (hL : L≤2*((q:ℝ)-(n:ℝ)/2)^2/n) :
    quantumThreshold n (Real.exp (-L))≤q := by
  apply errorProfileThreshold_le worstQuantumError n q _
  apply (worstQuantumError_le_binomialTail n q).trans
  apply (binomialTail_hoeffding hn hq).trans
  apply Real.exp_le_exp.mpr
  convert neg_le_neg hL using 1 <;> ring

#print axioms quantumThreshold_gt_of_log_budget
#print axioms quantumThreshold_le_of_log_budget
end AiMath.Quantum
