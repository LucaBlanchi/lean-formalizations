module

public import AiMath.QuantumAddressedExistence
public import AiMath.QuantumProbabilityBiased
public import AiMath.QuantumProbabilityWalsh
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem samplingSum_fintype_congr {Ω : Type*} (I J : Fintype Ω) (X : Ω → ℝ) :
    @Finset.sum Ω ℝ _ (@Finset.univ Ω I) X = @Finset.sum Ω ℝ _ (@Finset.univ Ω J) X := by
  cases Subsingleton.elim I J
  rfl

theorem samplingProb_fintype_congr {Ω : Type*} (I J : Fintype Ω) (w : Ω → ℝ) (E : Ω → Prop) :
    @finiteProb Ω I w E = @finiteProb Ω J w E := by
  cases Subsingleton.elim I J
  rfl

theorem samplingMean_fintype_congr {Ω : Type*} (I J : Fintype Ω) (w X : Ω → ℝ) :
    @finiteMean Ω I w X = @finiteMean Ω J w X := by
  cases Subsingleton.elim I J
  rfl

/-- The expected data character under independent Bernoulli(p) inclusions. -/
theorem biased_walsh_mean (k : ℕ) (p : ℝ) (S : Finset (Fin k)) :
    finiteMean (biasedWordWeight (n:=k) p) (walsh S) = (1-2*p)^S.card := by
  simp only [finiteMean,biasedWordWeight,walsh,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => biasedBitWeight p b * (if i ∈ S then bitSign b else 1))]
  have he (i : Fin k) : (∑ b : Bool, biasedBitWeight p b *
      (if i ∈ S then bitSign b else 1)) = if i ∈ S then 1-2*p else 1 := by
    by_cases h : i ∈ S <;> simp [h,biasedBitWeight,bitSign] <;> ring
  simp_rw [he]
  rw [Finset.prod_ite]
  simp

/-- The exact probability that two independent selected subsets coincide. -/
theorem biased_collision_mass (k : ℕ) (p : ℝ) :
    (∑ x : Cube k, (biasedWordWeight p x)^2) = (1-2*p*(1-p))^k := by
  simp only [biasedWordWeight,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_i : Fin k) b => (biasedBitWeight p b)^2)]
  have he : (∑ b : Bool, (biasedBitWeight p b)^2) = 1-2*p*(1-p) := by
    simp [biasedBitWeight]
    ring
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem biasedWeight_sum_one (k : ℕ) (p : ℝ) :
    ∑ x : Cube k, biasedWordWeight p x = 1 := by
  simpa only [biasedMean,mul_one] using biasedMean_one k p

/-- A direct MGF estimate retains the small inclusion probability in the query cap. -/
theorem biased_count_mgf (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    finiteMean (biasedWordWeight (n:=k) p) (fun x => Real.exp (t*realBitCount x)) ≤
      Real.exp ((k:ℝ)*p*(Real.exp t-1)) := by
  simp only [finiteMean,realBitCount,Finset.mul_sum,Real.exp_sum,
    biasedWordWeight,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_i : Fin k) b => biasedBitWeight p b * Real.exp (t*(if b then 1 else 0)))]
  have he : (∑ b : Bool, biasedBitWeight p b * Real.exp (t*(if b then 1 else 0))) =
      1+p*(Real.exp t-1) := by
    simp [biasedBitWeight]
    ring
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hnon : 0 ≤ 1+p*(Real.exp t-1) := by
    have := mul_nonneg hp (Real.exp_pos t).le
    nlinarith
  have hbound : 1+p*(Real.exp t-1) ≤ Real.exp (p*(Real.exp t-1)) := by
    simpa only [add_comm] using Real.add_one_le_exp (p*(Real.exp t-1))
  apply (pow_le_pow_left₀ hnon hbound k).trans
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  ring

/-- The query-cap failure of one row is exponentially small. -/
theorem biased_count_tail (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    finiteProb (biasedWordWeight (n:=k) p)
      (fun x => 3*(k:ℝ)*p+t ≤ realBitCount x) ≤ Real.exp (-t) := by
  apply (finiteMean_mono (biasedWordWeight_nonneg hp hp1)
    (X:=fun x => if 3*(k:ℝ)*p+t ≤ realBitCount x then 1 else 0)
    (Y:=fun x => Real.exp (realBitCount x)*Real.exp (-(3*(k:ℝ)*p+t))) ?_).trans
  · calc
      _ = finiteMean (biasedWordWeight (n:=k) p) (fun x => Real.exp (realBitCount x))*
          Real.exp (-(3*(k:ℝ)*p+t)) := by simp only [finiteMean,← mul_assoc,← Finset.sum_mul]
      _ ≤ Real.exp ((k:ℝ)*p*(Real.exp 1-1))*Real.exp (-(3*(k:ℝ)*p+t)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        simpa only [one_mul] using biased_count_mgf k hp hp1 1
      _ ≤ Real.exp (-t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have he := mul_le_mul_of_nonneg_left (le_of_lt Real.exp_one_lt_three)
          (mul_nonneg (Nat.cast_nonneg k) hp)
        nlinarith [mul_nonneg (Nat.cast_nonneg k) hp]
  · intro x
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    · positivity

/-- Simultaneous Fourier accuracy for every data character of the actual table. -/
theorem addressed_sampling_fourier {m k : ℕ} {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) :
    finiteProb (iidWeight (biasedWordWeight (n:=k) p)) (fun v : Cube m → Cube k =>
      ∃ S : Finset (Fin k), t ≤ |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
        (1-2*p)^S.card|) ≤
      (2:ℝ)^k * (2*Real.exp (-(2:ℝ)^m*t^2/8)) := by
  apply (finiteProb_exists_le_sum (iidWeight_nonneg (biasedWordWeight_nonneg hp hp1)) _).trans
  calc
    _ ≤ ∑ _S : Finset (Fin k), 2*Real.exp (-(Fintype.card (Cube m):ℝ)*t^2/8) := by
      apply Finset.sum_le_sum
      intro S _
      have h := finite_iid_average_tail (A:=Cube m) (biasedWordWeight (n:=k) p) (walsh S)
        (biasedWordWeight_nonneg hp hp1) (biasedWeight_sum_one k p)
        (fun x => by have h := walsh_sq S x; have ha := sq_abs (walsh S x); nlinarith [abs_nonneg (walsh S x)]) ht
      simp only [biased_walsh_mean] at h
      convert! h using 1
      exact samplingProb_fintype_congr _ _ _ _
    _ = _ := by simp [Cube,Fintype.card_finset,Fintype.card_pi]

/-- Simultaneous row-size bound for all addresses. -/
theorem addressed_sampling_sizes {m k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    finiteProb (iidWeight (biasedWordWeight (n:=k) p)) (fun v : Cube m → Cube k =>
      ∃ a, 3*(k:ℝ)*p+t ≤ realBitCount (v a)) ≤ (2:ℝ)^m*Real.exp (-t) := by
  apply (finiteProb_exists_le_sum (iidWeight_nonneg (biasedWordWeight_nonneg hp hp1)) _).trans
  calc
    _ ≤ ∑ _a : Cube m, Real.exp (-t) := by
      apply Finset.sum_le_sum
      intro a _
      have h := finiteMean_iid_eval (biasedWordWeight (n:=k) p) (biasedWeight_sum_one k p)
        (fun x => if 3*(k:ℝ)*p+t ≤ realBitCount x then (1:ℝ) else 0) a
      have hh := h.le.trans (biased_count_tail k hp hp1 t)
      convert! hh using 1
      exact samplingMean_fintype_congr _ _ _ _
    _ = _ := by simp [Cube,Fintype.card_pi]

/-- Collision bound for the actual biased table. -/
theorem addressed_sampling_collisions {m k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    finiteProb (iidWeight (biasedWordWeight (n:=k) p))
      (fun v : Cube m → Cube k => ¬Function.Injective v) ≤
      ((2:ℝ)^m)^2 * (1-2*p*(1-p))^k := by
  have h := finiteProb_iid_collision_bound (A:=Cube m) (biasedWordWeight (n:=k) p)
    (biasedWordWeight_nonneg hp hp1) (biasedWeight_sum_one k p)
  simp only [biased_collision_mass,Cube,Fintype.card_pi,Fintype.card_bool,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  convert! h using 1
  exact samplingProb_fintype_congr _ _ _ _

/-- A single finite probabilistic construction enforces all three table properties. -/
theorem addressed_sampling_exists {m k : ℕ} {p t ε : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hbudget : ((2:ℝ)^m)^2*(1-2*p*(1-p))^k + (2:ℝ)^m*Real.exp (-t) +
      (2:ℝ)^k*(2*Real.exp (-(2:ℝ)^m*ε^2/8)) < 1) :
    ∃ v : Cube m → Cube k, Function.Injective v ∧
      (∀ a, realBitCount (v a) < 3*(k:ℝ)*p+t) ∧
      ∀ S : Finset (Fin k), |(∑ a, walsh S (v a))/Fintype.card (Cube m) -
        (1-2*p)^S.card| < ε := by
  let w := biasedWordWeight (n:=k) p
  let E := fun v : Cube m → Cube k => ¬Function.Injective v
  let F := fun v : Cube m → Cube k => ∃ a, 3*(k:ℝ)*p+t ≤ realBitCount (v a)
  let G := fun v : Cube m → Cube k => ∃ S : Finset (Fin k), ε ≤
    |(∑ a, walsh S (v a))/Fintype.card (Cube m) - (1-2*p)^S.card|
  have hw := iidWeight_nonneg (A:=Cube m) (biasedWordWeight_nonneg (n:=k) hp hp1)
  have hu := iidWeight_sum_one (A:=Cube m) w (biasedWeight_sum_one k p)
  have he := addressed_sampling_collisions (m:=m) (k:=k) hp hp1
  have hf := addressed_sampling_sizes (m:=m) (k:=k) hp hp1 t
  have hg := addressed_sampling_fourier (m:=m) (k:=k) hp hp1 hε
  have hb : finiteProb (iidWeight w) (fun v => E v ∨ F v ∨ G v) < 1 := by
    have h := (finiteProb_union hw E (fun v => F v ∨ G v)).trans
      (add_le_add le_rfl (finiteProb_union hw F G))
    apply h.trans_lt
    have := add_le_add (add_le_add he hf) hg
    dsimp [E,F,G,w] at *
    linarith
  by_contra hn
  have hall (v : Cube m → Cube k) : E v ∨ F v ∨ G v := by
    by_contra h
    simp only [not_or,not_not] at h
    apply hn
    refine ⟨v,by simpa only [E,not_not] using h.1,?_,?_⟩
    · intro a
      exact lt_of_not_ge (fun ha => h.2.1 ⟨a,ha⟩)
    · intro S
      exact lt_of_not_ge (fun hS => h.2.2 ⟨S,hS⟩)
  have hone : finiteProb (iidWeight w) (fun v => E v ∨ F v ∨ G v) = 1 := by
    simp only [finiteProb,hall,ite_true,finiteMean,mul_one]
    convert! hu using 1
    exact samplingSum_fintype_congr _ _ _
  linarith


#print axioms addressed_sampling_exists
#print axioms addressed_sampling_fourier
#print axioms addressed_sampling_sizes
#print axioms addressed_sampling_collisions
end AiMath.Quantum
