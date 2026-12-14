module

public import AiMath.QuantumProbabilityMoments

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

theorem signMoment_average_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun a => c*f a)=c*uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring

theorem fairSignSum_power_step (n k : ℕ) :
    uniformAverage (fun w : Fin (n+1) → Bool => fairSignSum w^k)=
      uniformAverage (fun w : Fin n → Bool =>
        ((fairSignSum w+1)^k+(fairSignSum w-1)^k)/2) := by
  rw [← uniformAverage_equiv (signSuccEquiv n).symm]
  simp_rw [signSum_succ]
  rw [uniformAverage_product (fun (w : Fin n → Bool) (b : Bool) => (fairSignSum w+fairSign b)^k)]
  congr 1
  funext w
  simp [uniformAverage, fairSign, sub_eq_add_neg, add_comm]

theorem fairSignSum_sixth_step (n : ℕ) :
    uniformAverage (fun w : Fin (n+1) → Bool => fairSignSum w^6)=
      uniformAverage (fun w : Fin n → Bool => fairSignSum w^6)+
      15*uniformAverage (fun w : Fin n → Bool => fairSignSum w^4)+
      15*uniformAverage (fun w : Fin n → Bool => fairSignSum w^2)+1 := by
  rw [fairSignSum_power_step]
  have he (z : ℝ) : ((z+1)^6+(z-1)^6)/2=z^6+15*z^4+15*z^2+1 := by ring
  simp_rw [he]
  simp only [uniformAverage_add, signMoment_average_mul, uniformAverage_const]

theorem fairSignSum_eighth_step (n : ℕ) :
    uniformAverage (fun w : Fin (n+1) → Bool => fairSignSum w^8)=
      uniformAverage (fun w : Fin n → Bool => fairSignSum w^8)+
      28*uniformAverage (fun w : Fin n → Bool => fairSignSum w^6)+
      70*uniformAverage (fun w : Fin n → Bool => fairSignSum w^4)+
      28*uniformAverage (fun w : Fin n → Bool => fairSignSum w^2)+1 := by
  rw [fairSignSum_power_step]
  have he (z : ℝ) : ((z+1)^8+(z-1)^8)/2=z^8+28*z^6+70*z^4+28*z^2+1 := by ring
  simp_rw [he]
  simp only [uniformAverage_add, signMoment_average_mul, uniformAverage_const]

theorem fairSignSum_sixth_moment (n : ℕ) :
    uniformAverage (fun w : Fin n → Bool => fairSignSum w^6)=
      15*(n:ℝ)^3-30*(n:ℝ)^2+16*n := by
  induction n with
  | zero => simp [uniformAverage, fairSignSum]
  | succ n ih =>
    rw [fairSignSum_sixth_step, ih, fairSignSum_fourth_moment, fairSignSum_second_moment]
    push_cast
    ring

theorem fairSignSum_eighth_moment (n : ℕ) :
    uniformAverage (fun w : Fin n → Bool => fairSignSum w^8)=
      105*(n:ℝ)^4-420*(n:ℝ)^3+588*(n:ℝ)^2-272*n := by
  induction n with
  | zero => simp [uniformAverage, fairSignSum]
  | succ n ih =>
    rw [fairSignSum_eighth_step, ih, fairSignSum_sixth_moment,
      fairSignSum_fourth_moment, fairSignSum_second_moment]
    push_cast
    ring

theorem signSum_moment_transport (ι : Type*) [Fintype ι] (k : ℕ) :
    uniformAverage (fun w : ι → Bool => fairSignSum w^k)=
      uniformAverage (fun w : Fin (Fintype.card ι) → Bool => fairSignSum w^k) := by
  let e := Fintype.equivFin ι
  let E := e.arrowCongr (Equiv.refl Bool)
  have he (w : ι → Bool) : fairSignSum w=fairSignSum (E w) := by
    unfold fairSignSum
    rw [← e.sum_comp]
    simp [E, Equiv.arrowCongr_apply]
  simp_rw [he]
  exact uniformAverage_equiv E (fun v => fairSignSum v^k)

theorem fairSignSum_second_moment_fintype {ι : Type*} [Fintype ι] :
    uniformAverage (fun w : ι → Bool => fairSignSum w^2)=(Fintype.card ι:ℝ) := by
  rw [signSum_moment_transport, fairSignSum_second_moment]

theorem fairSignSum_sixth_moment_fintype {ι : Type*} [Fintype ι] :
    uniformAverage (fun w : ι → Bool => fairSignSum w^6)=
      15*(Fintype.card ι:ℝ)^3-30*(Fintype.card ι:ℝ)^2+16*Fintype.card ι := by
  rw [signSum_moment_transport, fairSignSum_sixth_moment]

theorem fairSignSum_eighth_moment_fintype {ι : Type*} [Fintype ι] :
    uniformAverage (fun w : ι → Bool => fairSignSum w^8)=
      105*(Fintype.card ι:ℝ)^4-420*(Fintype.card ι:ℝ)^3+
        588*(Fintype.card ι:ℝ)^2-272*Fintype.card ι := by
  rw [signSum_moment_transport, fairSignSum_eighth_moment]

#print axioms fairSignSum_eighth_moment_fintype
end AiMath.Quantum
