module

public import AiMath.QuantumRecoveryProduct
public import AiMath.QuantumRecoveryChildren

@[expose] public section

namespace AiMath.Quantum

noncomputable def recoveryCost (J : ℕ) : ℝ :=
  4096*(J:ℝ)*(Real.sqrt 2+1)+3

 theorem recoveryCost_ge_three (J : ℕ) : (3:ℝ)≤recoveryCost J := by
  have h := mul_nonneg (by positivity : 0≤4096*(J:ℝ))
    (by positivity : 0≤Real.sqrt 2+1)
  dsimp [recoveryCost]
  linarith

 theorem recovery_sparse_total_cost {r : ℕ} {h : ℝ} (J : ℕ)
    (hr : 0<r) (hh : 0≤h) (hK : 0<recoveryThreshold r h)
    (hs : 2*recoveryThreshold r h<r) :
    ((2*recoveryThreshold r h+1+recoveryChildBudget r (recoveryThreshold r h) J:ℕ):ℝ)≤
      recoveryCost J*(h+1) := by
  obtain ⟨hk,hsqrt⟩ := recovery_nontrivial_threshold_cost hr hh hs
  have hK1 : (1:ℝ)≤(recoveryThreshold r h:ℝ) := by exact_mod_cast hK
  have hmax : max (recoveryThreshold r h:ℝ) 1=(recoveryThreshold r h:ℝ) := max_eq_left hK1
  have hc : (Nat.ceil (Real.sqrt ((recoveryThreshold r h:ℝ)*(r:ℝ))):ℝ)≤Real.sqrt 2*h+1 := by
    have hceil := (Nat.ceil_lt_add_one
      (by positivity : 0≤Real.sqrt ((recoveryThreshold r h:ℝ)*(r:ℝ)))).le
    exact hceil.trans (by simpa only [mul_comm] using add_le_add hsqrt (le_refl (1:ℝ)))
  have hJ : (0:ℝ)≤J := Nat.cast_nonneg _
  have hbudget : (recoveryChildBudget r (recoveryThreshold r h) J:ℝ)≤
      4096*(J:ℝ)*(Real.sqrt 2*h+1) := by
    unfold recoveryChildBudget
    push_cast
    rw [hmax]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  push_cast
  dsimp [recoveryCost]
  have hJh := mul_nonneg hJ hh
  have hJs := mul_nonneg hJ (Real.sqrt_nonneg (2:ℝ))
  nlinarith

 theorem recovery_easy_total_cost {h : ℝ} (J : ℕ) (hh : 0≤h) :
    2*h+1≤recoveryCost J*(h+1) := by
  have hC:=recoveryCost_ge_three J
  have hp:=mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0≤h+1)
  nlinarith

#print axioms recovery_sparse_total_cost
#print axioms recovery_easy_total_cost
end AiMath.Quantum
