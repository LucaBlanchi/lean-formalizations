module

public import AiMath.QuantumProbabilityMarkov
public import AiMath.QuantumCube

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

theorem walshProbability_fintype_congr {α : Type*} (I J : Fintype α) (E : α → Prop) :
    @uniformProbability α I E = @uniformProbability α J E := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

theorem walshAverage_fintype_congr {α : Type*} (I J : Fintype α) (f : α → ℝ) :
    @uniformAverage α I f = @uniformAverage α J f := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

/-- The Boolean mask that realizes a Walsh character as a sign. -/
noncomputable def walshMask {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : Bool :=
  decide (walsh S x = -1)

theorem fairSign_walshMask {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    fairSign (walshMask S x) = walsh S x := by
  have hs := walsh_sq S x
  have hp : (walsh S x-1)*(walsh S x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h|h
  · have hh : walsh S x=1 := by linarith
    norm_num [walshMask, fairSign, hh]
  · have hh : walsh S x= -1 := by linarith
    norm_num [walshMask, fairSign, hh]

theorem maskedSignCoefficient_walsh {n : ℕ} (S : Finset (Fin n)) (w : Cube n → Bool) :
    maskedSignCoefficient (walshMask S) w = fourier (fun x => fairSign (w x)) S := by
  unfold maskedSignCoefficient uniformAverage fourier
  simp_rw [fairSign_walshMask]
  simp only [Cube, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The manuscript's literal Fourier fourth-moment parameter. -/
noncomputable def quantumKappa {n : ℕ} (w : Cube n → Bool) : ℝ :=
  (2:ℝ)^n * ∑ S : Finset (Fin n), (fourier (fun x => fairSign (w x)) S)^4

theorem quantumKappa_eq_fourthAggregate {n : ℕ} (w : Cube n → Bool) :
    quantumKappa w = fourthAggregate (@walshMask n) w := by
  simp only [quantumKappa, fourthAggregate, maskedSignCoefficient_walsh]
  congr 1
  simp [Cube]

theorem quantumKappa_expectation (n : ℕ) :
    uniformAverage (@quantumKappa n) = 3-2/(2:ℝ)^n := by
  have hc : Fintype.card (Finset (Fin n)) = Fintype.card (Cube n) := by simp [Cube]
  have h := fourthAggregate_expectation (@walshMask n) hc
  have hfun : fourthAggregate (@walshMask n) = @quantumKappa n := by
    funext w
    exact (quantumKappa_eq_fourthAggregate w).symm
  rw [hfun] at h
  simp only [Cube, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (walshAverage_fintype_congr _ _ _).trans h

theorem quantumKappa_small_tail {n : ℕ} {γ : ℝ} (hγ : 0<γ) :
    uniformProbability (fun w : Cube n → Bool => (Real.sqrt γ)⁻¹≤quantumKappa w) ≤
      3*Real.sqrt γ := by
  have hc : Fintype.card (Finset (Fin n)) = Fintype.card (Cube n) := by simp [Cube]
  have h := fourthAggregate_small_tail (@walshMask n) hc hγ
  simp_rw [← quantumKappa_eq_fourthAggregate] at h
  exact (walshProbability_fintype_congr _ _ _).le.trans h

#print axioms quantumKappa_expectation
#print axioms quantumKappa_small_tail
end AiMath.Quantum
