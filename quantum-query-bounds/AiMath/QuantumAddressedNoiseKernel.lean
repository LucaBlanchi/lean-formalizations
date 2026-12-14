module

public import AiMath.QuantumAddressedNoiseCube
public import AiMath.QuantumProbabilityBiased
public import AiMath.QuantumCubePairing

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

theorem biasedMean_head {n : ℕ} (p : ℝ) (f : Cube (n+1) → ℝ) :
    biasedMean p f = (1-p)*biasedMean p (fun y => f (Fin.cons false y))+
      p*biasedMean p (fun y => f (Fin.cons true y)) := by
  unfold biasedMean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun w => biasedWordWeight p w*f w)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (∑ y,biasedWordWeight p (Fin.cons true y)*f (Fin.cons true y))+
    (∑ y,biasedWordWeight p (Fin.cons false y)*f (Fin.cons false y)) = _
  simp only [biasedWordWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,biasedBitWeight,
    Bool.false_eq_true,ite_false,ite_true]
  simp_rw [mul_assoc,← Finset.mul_sum]
  ring

 theorem cubeTranslate_head {n : ℕ} (b : Bool) (y : Cube n) (x : Cube (n+1)) :
    cubeTranslate (Fin.cons b y) x = Fin.cons (xor (x 0) b) (cubeTranslate y (Fin.tail x)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [cubeTranslate,Fin.tail]

/-- The recursive noise operator is exactly convolution by independent
Bernoulli coordinate flips. -/
 theorem cubeNoise_eq_biasedMean (n : ℕ) (p : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    cubeNoise n (1-2*p) f x = biasedMean p (fun y => f (cubeTranslate y x)) := by
  induction n with
  | zero =>
    have he (y : Cube 0) : cubeTranslate y x = x := by funext i; exact Fin.elim0 i
    simp [cubeNoise,biasedMean,biasedWordWeight,he]
  | succ n ih =>
    rw [biasedMean_head]
    simp_rw [cubeTranslate_head]
    simp only [cubeNoise]
    cases hx : x 0 <;> simp only [hx,Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
    all_goals rw [ih,ih]
    all_goals ring

end AiMath.Quantum

