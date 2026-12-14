module

public import AiMath.QuantumProbabilityMoments

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

/-- The probability of a single Bernoulli(p) bit. -/
def biasedBitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Product density on the full word space, not a postulated binomial law. -/
def biasedWordWeight {n : ℕ} (p : ℝ) (w : Fin n → Bool) : ℝ :=
  ∏ i, biasedBitWeight p (w i)

noncomputable def biasedMean {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ w, biasedWordWeight p w*f w

noncomputable def biasedProbability {n : ℕ} (p : ℝ) (E : (Fin n → Bool) → Prop) : ℝ :=
  biasedMean p (fun w => if E w then 1 else 0)

noncomputable def realBitCount {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i, if w i then 1 else 0

theorem biasedWordWeight_nonneg {n : ℕ} {p : ℝ} (hp : 0≤p) (hp1 : p≤1)
    (w : Fin n → Bool) : 0≤biasedWordWeight p w := by
  apply Finset.prod_nonneg
  intro i _
  cases w i <;> simp [biasedBitWeight] <;> linarith

theorem biasedMean_mono {n : ℕ} {p : ℝ} (hp : 0≤p) (hp1 : p≤1)
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ w, f w≤g w) :
    biasedMean p f≤biasedMean p g := by
  unfold biasedMean
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (hfg w) (biasedWordWeight_nonneg hp hp1 w)

theorem biasedMean_add {n : ℕ} (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    biasedMean p (fun w => f w+g w)=biasedMean p f+biasedMean p g := by
  simp [biasedMean, mul_add, Finset.sum_add_distrib]

theorem biasedMean_sub {n : ℕ} (p : ℝ) (f g : (Fin n → Bool) → ℝ) :
    biasedMean p (fun w => f w-g w)=biasedMean p f-biasedMean p g := by
  simp [biasedMean, mul_sub, Finset.sum_sub_distrib]

theorem biasedMean_mul {n : ℕ} (p c : ℝ) (f : (Fin n → Bool) → ℝ) :
    biasedMean p (fun w => c*f w)=c*biasedMean p f := by
  unfold biasedMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem biasedMean_one (n : ℕ) (p : ℝ) :
    biasedMean p (fun _ : Fin n → Bool => 1)=1 := by
  simp only [biasedMean, mul_one, biasedWordWeight]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => biasedBitWeight p b)]
  have he : (∑ b : Bool, biasedBitWeight p b)=1 := by simp [biasedBitWeight]
  simp_rw [he]
  simp

theorem biasedMean_const (n : ℕ) (p c : ℝ) :
    biasedMean p (fun _ : Fin n → Bool => c)=c := by
  have h := biasedMean_mul p c (fun _ : Fin n → Bool => 1)
  simpa only [mul_one, biasedMean_one] using h

theorem realBitCount_succ (n : ℕ) (v : (Fin n → Bool) × Bool) :
    realBitCount ((signSuccEquiv n).symm v)=realBitCount v.1+(if v.2 then 1 else 0) := by
  change (∑ i : Fin (n+1), if (Fin.cases v.2 v.1 i : Bool) then (1:ℝ) else 0) = _
  rw [Fin.sum_univ_succ]
  change (if v.2 then (1:ℝ) else 0)+realBitCount v.1 = _
  ring

theorem biasedWordWeight_succ (n : ℕ) (p : ℝ) (v : (Fin n → Bool) × Bool) :
    biasedWordWeight p ((signSuccEquiv n).symm v)=
      biasedWordWeight p v.1*biasedBitWeight p v.2 := by
  simp [biasedWordWeight, signSuccEquiv, Fin.prod_univ_succ, mul_comm]

/-- One-bit recursion on the actual product law. -/
theorem biasedMean_count_succ (n : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    biasedMean p (fun w : Fin (n+1) → Bool => f (realBitCount w)) =
      biasedMean p (fun w : Fin n → Bool =>
        (1-p)*f (realBitCount w)+p*f (realBitCount w+1)) := by
  unfold biasedMean
  rw [← (signSuccEquiv n).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [biasedWordWeight_succ, realBitCount_succ]
  apply Finset.sum_congr rfl
  intro w _
  simp [biasedBitWeight]
  ring

theorem biasedMean_count (n : ℕ) (p : ℝ) :
    biasedMean p (@realBitCount n) = n*p := by
  induction n with
  | zero => simp [biasedMean, biasedWordWeight, realBitCount]
  | succ n ih =>
    have he (z : ℝ) : (1-p)*z+p*(z+1)=z+p := by ring
    have hr := biasedMean_count_succ n p id
    simp only [id_eq, he] at hr
    rw [hr, biasedMean_add, biasedMean_const, ih]
    push_cast
    ring

theorem biasedMean_count_sq (n : ℕ) (p : ℝ) :
    biasedMean p (fun w : Fin n → Bool => realBitCount w^2) =
      n*p*(1-p)+(n*p)^2 := by
  induction n with
  | zero => simp [biasedMean, biasedWordWeight, realBitCount]
  | succ n ih =>
    have he (z : ℝ) : (1-p)*z^2+p*(z+1)^2=z^2+(2*p)*z+p := by ring
    rw [biasedMean_count_succ n p (fun z => z^2)]
    simp_rw [he]
    rw [biasedMean_add, biasedMean_add, biasedMean_mul, biasedMean_const,
      biasedMean_count, ih]
    push_cast
    ring

theorem biasedMean_count_variance (n : ℕ) (p : ℝ) :
    biasedMean p (fun w : Fin n → Bool => (realBitCount w-n*p)^2)=n*p*(1-p) := by
  have he (z : ℝ) : (z-n*p)^2=z^2-(2*n*p)*z+(n*p)^2 := by ring
  simp_rw [he]
  rw [biasedMean_add, biasedMean_sub, biasedMean_mul, biasedMean_const,
    biasedMean_count, biasedMean_count_sq]
  ring

#print axioms biasedMean_count_variance
end AiMath.Quantum
