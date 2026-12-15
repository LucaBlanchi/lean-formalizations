module

public import Matrices.CentralizerCost
public import Matrices.PrescribedPairExponent

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module LocalOrder Finset Filter Factors
open scoped ENNReal Classical
noncomputable section

def chainCost (n : ℕ) (L B : ℝ) :=
  (1 + chainAllowance n L B * 2^(6*n^2+1))^n

theorem chainCost_finite (n : ℕ) (L B : ℝ) : chainCost n L B ≠ ⊤ := by
  have hc := chainAllowance_ne_top n L B
  unfold chainCost
  finiteness

variable {n r : ℕ} (F : Factors n r) (w : Columns n r) {T : ℝ}

theorem orbital_chain (L B : ℝ) (hr : r ≤ n) (ht : Real.exp 1 ≤ T)
    (hu : testRadius n 1 ≤ T) :
    chainFactor n L B (testRadius n T)^r ≤
      chainCost n L B * ENNReal.ofReal (Real.log (2*T))^orbitalPower n := by
  have ht0 := (Real.exp_pos 1).trans_le ht
  have hl : 1 ≤ Real.log (2*T) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have he : testRadius n T = testRadius n 1 * T := by unfold testRadius;ring
  have hm : testRadius n T ≤ (2*T)^2 := by rw [he]; nlinarith
  have hf : ENNReal.ofReal (Real.log (testRadius n T)) ≤
      2 * ENNReal.ofReal (Real.log (2*T)) := by
    by_cases h : testRadius n T = 0
    · simp [h]
    have hp : 0 < testRadius n T := lt_of_le_of_ne (by unfold testRadius; positivity) (Ne.symm h)
    have hh := Real.log_le_log hp hm
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal hh
  have hx : 1 ≤ ENNReal.ofReal (Real.log (2*T)) := ENNReal.one_le_ofReal.mpr hl
  calc
    _ ≤ ((1+chainAllowance n L B * 2^(6*n^2+1)) *
        ENNReal.ofReal (Real.log (2*T))^(6*n^2+1))^r := by
      refine pow_le_pow_left₀ bot_le ?_ _
      unfold chainFactor
      refine (mul_le_mul_right (pow_le_pow_left₀ bot_le hf _) _).trans ?_
      rw [mul_pow,←mul_assoc]
      exact mul_le_mul_left le_add_self _
    _ ≤ _ := by
      rw [mul_pow,←pow_mul]
      exact mul_le_mul' (pow_le_pow_right₀ le_self_add hr) (pow_le_pow_right₀ hx
        ((Nat.mul_le_mul_left _ hr).trans (Nat.le_add_right _ _)))

def radiusCost (n : ℕ) := (1 + ENNReal.ofReal (2*testRadius n 1))^(n^2)

theorem orbital_radius (a : F.Inputs w T) (ht : 0 ≤ T) :
    (∏ s, ENNReal.ofReal (testRadius n T) ^
      (length w s ^ 2 * (F.p (primary w s)).natDegree.choose 2)) *
      ENNReal.ofReal (2*testRadius n T) ^
        (∑ p:UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) ≤
      radiusCost n * ENNReal.ofReal T ^ exponent F w := by
  rw [prod_pow_eq_pow_sum,mul_comm]
  have hp : ENNReal.ofReal (testRadius n T) ≤ ENNReal.ofReal (2*testRadius n T) := by
    have : 0 ≤ testRadius n T := by unfold testRadius; positivity
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mul_le_mul_right (pow_le_pow_left₀ bot_le hp _) _).trans ?_
  rw [←pow_add,←F.active_pair_exponent (F.inputs_prop w T a).2.1 (F.inputs_prop w T a).2.2,
    show 2*testRadius n T = (2*testRadius n 1)*T by unfold testRadius;ring,
    ENNReal.ofReal_mul' ht,mul_pow]
  exact mul_le_mul_left ((pow_le_pow_left₀ bot_le le_add_self _).trans
    (pow_le_pow_right₀ le_self_add (by unfold exponent; omega))) _
end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module LocalOrder Finset Filter Factors
open scoped ENNReal Classical
noncomputable section

def orbitalConstant (n : ℕ) (L B : ℝ) :=
  qrSphereMass n * cap n ^ (2*n^2) * overlapCost n * radiusCost n * chainCost n L B *
    sphereCost n ^ n * (min (windowMass n) 1)⁻¹

theorem orbitalConstant_finite (n : ℕ) (L B : ℝ) : orbitalConstant n L B ≠ ⊤ := by
  have ha := qrSphereMass_ne_top n
  have hb := chainCost_finite n L B
  have hc := cap_finite n
  have hd := sphereCost_finite n
  have he := ENNReal.inv_ne_top.mpr (lt_min (windowMass_pos n) zero_lt_one).ne'
  unfold orbitalConstant radiusCost
  finiteness

private theorem combine_prices {x S W P R C D H O V A M I Q U J Y Z : ℝ≥0∞}
    (hx : x * (S*W) ≤ P * ((C*R*D)*(O*(V*H))))
    (hs : 1 ≤ A*S) (hw : 0 < W) (ht : W ≠ ⊤)
    (hc : C ≤ M) (hr : R*V ≤ I*Q) (hd : D ≤ U) (hh : H ≤ J*Y) (hz : Z = P*M*O*I*J*A*W⁻¹) :
    x ≤ Z*Q*Y*U := by
  calc
    _ ≤ x * (A*S) := by simpa using mul_le_mul_right hs x
    _ = x * (S*W) * A * W⁻¹ := by
      rw [show x * (S*W) * A * W⁻¹ = x * (A*S) * (W * W⁻¹) by ac_rfl,
        ENNReal.mul_inv_cancel hw.ne' ht,mul_one]
    _ ≤ P * ((C*R*D)*(O*(V*H))) * A * W⁻¹ := by gcongr
    _ = P*C*O*(R*V)*H*D*A*W⁻¹ := by ac_rfl
    _ ≤ P*M*O*(I*Q)*(J*Y)*U*A*W⁻¹ := by gcongr
    _ = _ := by rw [hz]; ac_rfl
end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module LocalOrder Finset Filter Factors
open scoped ENNReal Classical
noncomputable section

variable {n r : ℕ} (F : Factors n r) (w : Columns n r) {T : ℝ}

theorem orbital_upper (L B : ℝ) (a : F.Inputs w T) (ht : Real.exp 1 ≤ T) (hu : testRadius n 1 ≤ T)
    (h : (typeCount F w T:ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤ F.orbitalPrice w L B T) :
    (typeCount F w T:ℝ≥0∞) ≤ orbitalConstant n L B * ENNReal.ofReal T ^ exponent F w *
      ENNReal.ofReal (Real.log (2*T))^orbitalPower n *
      ∏ i, ((orderIndex (F.p i)).divisors.card:ℝ≥0∞)^orbitalPower n := by
  have hc := F.countActive_le (F.inputs_prop w T a).2.1 (F.inputs_prop w T a).2.2
  have hd : (typeCount F w T:ℝ≥0∞) * (blockSphere (F.dims w) * min (windowMass n) 1) ≤
      F.orbitalPrice w L B T := (mul_le_mul_right (mul_le_mul_right (min_le_left _ _) _) _).trans h
  unfold Factors.orbitalPrice at hd
  rw [prod_mul_distrib,prod_mul_distrib] at hd
  exact combine_prices hd (sphereCost_bound _ (inputs_size a) hc)
    (lt_min (windowMass_pos n) zero_lt_one) (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top))
    (F.orbital_cap w a) (orbital_radius F w a ((Real.exp_pos _).trans_le ht).le)
    (F.orbital_tau w a) (orbital_chain L B hc ht hu) rfl

end
end Matrices.Prescribed

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module LocalOrder Finset Filter Factors
open scoped ENNReal Classical
noncomputable section

theorem eventualTypeBound_of_orbital (n : ℕ) (L B : ℝ)
    (h : ∀ᶠ T : ℝ in atTop, ∀ {r : ℕ} (F : Factors n r) (w : Columns n r) (_a : F.Inputs w T),
      (typeCount F w T:ℝ≥0∞) * (blockSphere (F.dims w) * windowMass n) ≤ F.orbitalPrice w L B T) :
    EventualTypeBound n := by
  refine ⟨(orbitalConstant n L B).toReal + 1,orbitalPower n,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (testRadius n 1)]
    with T hh ht hu
  intro r F w
  have ht0 := (Real.exp_pos 1).trans_le ht
  have hl : 1 ≤ Real.log (2*T) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hl0 := zero_le_one.trans hl
  by_cases ha : Nonempty (F.Inputs w T)
  · let a := Classical.choice ha
    have hc := orbitalConstant_finite n L B
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (orbital_upper F w L B a ht hu (hh F w a))
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_prod,
      ENNReal.toReal_natCast,ENNReal.toReal_ofReal ht0.le,ENNReal.toReal_ofReal hl0] at he
    exact he.trans (by gcongr; linarith)
  have hem : IsEmpty (F.Inputs w T) := not_nonempty_iff.mp ha
  rw [←F.inputs_card w T,Fintype.card_eq_zero,Nat.cast_zero]
  positivity

end
end Matrices.Prescribed
