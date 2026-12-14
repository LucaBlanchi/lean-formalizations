module

public import AiMath.QuantumProbabilitySigns

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- Split the last independent bit without conditioning the sample space. -/
def signSuccEquiv (n : ℕ) : (Fin (n+1) → Bool) ≃ ((Fin n → Bool) × Bool) where
  toFun w := (fun i => w i.succ, w 0)
  invFun v := Fin.cases v.2 v.1
  left_inv w := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv v := by cases v; rfl

theorem signSum_succ (n : ℕ) (v : (Fin n → Bool) × Bool) :
    fairSignSum ((signSuccEquiv n).symm v) = fairSignSum v.1 + fairSign v.2 := by
  simp [fairSignSum, Fin.sum_univ_succ, signSuccEquiv, add_comm]

theorem signSum_second_step (n : ℕ) :
    uniformAverage (fun w : Fin (n+1) → Bool => fairSignSum w ^ 2) =
      uniformAverage (fun w : Fin n → Bool => fairSignSum w ^ 2) + 1 := by
  rw [← uniformAverage_equiv (signSuccEquiv n).symm]
  simp_rw [signSum_succ]
  rw [uniformAverage_product (fun (w : Fin n → Bool) (b : Bool) => (fairSignSum w + fairSign b)^2)]
  have hb (w : Fin n → Bool) :
      uniformAverage (fun b : Bool => (fairSignSum w + fairSign b)^2) =
        fairSignSum w ^ 2 + 1 := by
    simp [uniformAverage]
    ring
  simp_rw [hb]
  rw [uniformAverage_add, uniformAverage_const]

theorem signSum_fourth_step (n : ℕ) :
    uniformAverage (fun w : Fin (n+1) → Bool => fairSignSum w ^ 4) =
      uniformAverage (fun w : Fin n → Bool => fairSignSum w ^ 4) +
        6*uniformAverage (fun w : Fin n → Bool => fairSignSum w ^ 2) + 1 := by
  rw [← uniformAverage_equiv (signSuccEquiv n).symm]
  simp_rw [signSum_succ]
  rw [uniformAverage_product (fun (w : Fin n → Bool) (b : Bool) => (fairSignSum w + fairSign b)^4)]
  have hb (w : Fin n → Bool) :
      uniformAverage (fun b : Bool => (fairSignSum w + fairSign b)^4) =
        fairSignSum w ^ 4 + 6*fairSignSum w ^ 2 + 1 := by
    simp [uniformAverage]
    ring
  simp_rw [hb]
  rw [uniformAverage_add, uniformAverage_add, uniformAverage_const]
  have hm : uniformAverage (fun w : Fin n → Bool => 6*fairSignSum w^2) =
      6*uniformAverage (fun w : Fin n → Bool => fairSignSum w^2) := by
    unfold uniformAverage
    rw [← Finset.mul_sum]
    ring
  rw [hm]

theorem fairSignSum_second_moment (n : ℕ) :
    uniformAverage (fun w : Fin n → Bool => fairSignSum w ^ 2) = (n:ℝ) := by
  induction n with
  | zero => simp [uniformAverage, fairSignSum]
  | succ n ih => rw [signSum_second_step, ih]; simp

theorem fairSignSum_fourth_moment (n : ℕ) :
    uniformAverage (fun w : Fin n → Bool => fairSignSum w ^ 4) = 3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => simp [uniformAverage, fairSignSum]
  | succ n ih =>
    rw [signSum_fourth_step, ih, fairSignSum_second_moment]
    push_cast
    ring

/-- Transport the exact moment through a bijection of the coordinate set. -/
theorem fairSignSum_fourth_moment_fintype {ι : Type*} [Fintype ι] :
    uniformAverage (fun w : ι → Bool => fairSignSum w ^ 4) =
      3*(Fintype.card ι:ℝ)^2-2*Fintype.card ι := by
  let e := Fintype.equivFin ι
  let E := e.arrowCongr (Equiv.refl Bool)
  have he (w : ι → Bool) : fairSignSum w = fairSignSum (E w) := by
    unfold fairSignSum
    rw [← e.sum_comp]
    simp [E, Equiv.arrowCongr_apply]
  simp_rw [he]
  rw [uniformAverage_equiv E (fun v => fairSignSum v^4)]
  exact fairSignSum_fourth_moment _

/-- Multiplication by a fixed sign pattern is a permutation of random signs. -/
def signMaskEquiv {ι : Type*} (mask : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun w i := w i ^^ mask i
  invFun w i := w i ^^ mask i
  left_inv w := by
    funext i
    change ((w i ^^ mask i) ^^ mask i) = w i
    cases w i <;> cases mask i <;> rfl
  right_inv w := by
    funext i
    change ((w i ^^ mask i) ^^ mask i) = w i
    cases w i <;> cases mask i <;> rfl

@[simp] theorem fairSign_xor (a b : Bool) : fairSign (a ^^ b) = fairSign a * fairSign b := by
  cases a <;> cases b <;> norm_num [fairSign]

/-- A normalized Fourier-type coefficient for any fixed ±1 mask. -/
noncomputable def maskedSignCoefficient {ι : Type*} [Fintype ι]
    (mask : ι → Bool) (w : ι → Bool) : ℝ :=
  uniformAverage (fun i => fairSign (mask i)*fairSign (w i))

theorem maskedSignCoefficient_eq {ι : Type*} [Fintype ι]
    (mask w : ι → Bool) :
    maskedSignCoefficient mask w = fairSignSum (signMaskEquiv mask w)/(Fintype.card ι:ℝ) := by
  simp [maskedSignCoefficient, uniformAverage, fairSignSum, signMaskEquiv, mul_comm]

theorem maskedSignCoefficient_fourth_moment {ι : Type*} [Fintype ι]
    (mask : ι → Bool) :
    uniformAverage (fun w : ι → Bool => maskedSignCoefficient mask w ^ 4) =
      (3*(Fintype.card ι:ℝ)^2-2*Fintype.card ι)/(Fintype.card ι:ℝ)^4 := by
  simp_rw [maskedSignCoefficient_eq, div_pow]
  simp_rw [div_eq_mul_inv]
  rw [uniformAverage_mul_right]
  rw [uniformAverage_equiv (signMaskEquiv mask) (fun v => fairSignSum v^4)]
  rw [fairSignSum_fourth_moment_fintype]

/-- The expected Fourier fourth-moment aggregate is independent of the masks;
orthogonality is not needed for this expectation. -/
noncomputable def fourthAggregate {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    (masks : ζ → ι → Bool) (w : ι → Bool) : ℝ :=
  (Fintype.card ι:ℝ) * ∑ z, maskedSignCoefficient (masks z) w ^ 4

theorem fourthAggregate_nonneg {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    (masks : ζ → ι → Bool) (w : ι → Bool) : 0 ≤ fourthAggregate masks w := by
  unfold fourthAggregate
  positivity

theorem fourthAggregate_expectation {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    [Nonempty ι] (masks : ζ → ι → Bool) (hcard : Fintype.card ζ = Fintype.card ι) :
    uniformAverage (fourthAggregate masks) = 3-2/(Fintype.card ι:ℝ) := by
  have hm : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fourthAggregate
  have hmul : uniformAverage (fun w : ι → Bool => (Fintype.card ι:ℝ)*
      ∑ z, maskedSignCoefficient (masks z) w^4) =
      (Fintype.card ι:ℝ)*uniformAverage (fun w : ι → Bool =>
      ∑ z, maskedSignCoefficient (masks z) w^4) := by
    unfold uniformAverage
    rw [← Finset.mul_sum]
    ring
  rw [hmul, uniformAverage_sum]
  simp_rw [maskedSignCoefficient_fourth_moment]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp <;> ring

#print axioms fairSignSum_fourth_moment
#print axioms fourthAggregate_expectation
end AiMath.Quantum
