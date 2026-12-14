module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped BigOperators

/-- Actual finite jets at a specified point, with one common scale. This
is an intermediate bound, instantiated from the actual packet below. -/
def scalarJetBound (k : ℕ) (f : ℝ → ℝ) (x H A : ℝ) : Prop :=
  ∀ i ≤ k, |iteratedDeriv i f x| ≤ H*A^i

theorem scalarJetBound.height_nonneg {k : ℕ} {f : ℝ → ℝ} {x H A : ℝ}
    (hf : scalarJetBound k f x H A) : 0 ≤ H := by
  have h := hf 0 (Nat.zero_le k)
  simp only [iteratedDeriv_zero,pow_zero,mul_one] at h
  exact (abs_nonneg _).trans h

theorem scalarJetBound.order_mono {k l : ℕ} {f : ℝ → ℝ} {x H A : ℝ}
    (hf : scalarJetBound k f x H A) (hl : l ≤ k) : scalarJetBound l f x H A :=
  fun i hi => hf i (hi.trans hl)

theorem scalarJetBound.height_mono {k : ℕ} {f : ℝ → ℝ} {x H K A : ℝ}
    (hf : scalarJetBound k f x H A) (hA : 0 ≤ A) (hHK : H ≤ K) :
    scalarJetBound k f x K A := by
  intro i hi
  exact (hf i hi).trans (mul_le_mul_of_nonneg_right hHK (pow_nonneg hA i))

theorem scalarJetBound.neg {k : ℕ} {f : ℝ → ℝ} {x H A : ℝ}
    (hf : scalarJetBound k f x H A) : scalarJetBound k (-f) x H A := by
  intro i hi
  simpa only [iteratedDeriv_neg,abs_neg] using hf i hi

theorem scalarJetBound.add {k : ℕ} {f g : ℝ → ℝ} {x H K A : ℝ}
    (hfc : ContDiffAt ℝ k f x) (hgc : ContDiffAt ℝ k g x)
    (hf : scalarJetBound k f x H A) (hg : scalarJetBound k g x K A) :
    scalarJetBound k (f+g) x (H+K) A := by
  intro i hi
  rw [iteratedDeriv_add (hfc.of_le (by exact_mod_cast hi)) (hgc.of_le (by exact_mod_cast hi))]
  calc
    _ ≤ |iteratedDeriv i f x|+|iteratedDeriv i g x| := abs_add_le _ _
    _ ≤ H*A^i+K*A^i := add_le_add (hf i hi) (hg i hi)
    _ = _ := by ring

theorem scalarJetBound.sub {k : ℕ} {f g : ℝ → ℝ} {x H K A : ℝ}
    (hfc : ContDiffAt ℝ k f x) (hgc : ContDiffAt ℝ k g x)
    (hf : scalarJetBound k f x H A) (hg : scalarJetBound k g x K A) :
    scalarJetBound k (f-g) x (H+K) A := by
  have h := scalarJetBound.add hfc hgc.neg hf hg.neg
  have he : f-g=f+(fun y => -g y) := by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,sub_eq_add_neg]
  intro i hi
  rw [he]
  exact h i hi

theorem scalarJetBound.const_mul {k : ℕ} {f : ℝ → ℝ} {x H A : ℝ}
    (hf : scalarJetBound k f x H A) (c : ℝ) :
    scalarJetBound k (fun y => c*f y) x (|c| *H) A := by
  intro i hi
  rw [iteratedDeriv_const_mul_field,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg c)).trans_eq (by ring)

theorem scalarJetBound.deriv {k : ℕ} {f : ℝ → ℝ} {x H A : ℝ}
    (hf : scalarJetBound (k+1) f x H A) : scalarJetBound k (deriv f) x (H*A) A := by
  intro i hi
  have h := hf (i+1) (by omega)
  rw [iteratedDeriv_succ'] at h
  convert h using 1 <;> rw [pow_succ] <;> ring

/-- Leibniz's formula gives a uniform finite-jet product bound. No Taylor
remainder or desired walk-error estimate is assumed in this algebra. -/
theorem scalarJetBound.mul {k : ℕ} {f g : ℝ → ℝ} {x H K A : ℝ}
    (hfc : ContDiffAt ℝ k f x) (hgc : ContDiffAt ℝ k g x)
    (hf : scalarJetBound k f x H A) (hg : scalarJetBound k g x K A) (hA : 0 ≤ A) :
    scalarJetBound k (f*g) x ((2:ℝ)^k*H*K) A := by
  have hH := hf.height_nonneg
  have hK := hg.height_nonneg
  intro q hq
  rw [iteratedDeriv_mul (hfc.of_le (by exact_mod_cast hq)) (hgc.of_le (by exact_mod_cast hq))]
  calc
    _ ≤ ∑ i ∈ Finset.range (q+1), |(q.choose i:ℝ)*iteratedDeriv i f x*iteratedDeriv (q-i) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (q+1), (q.choose i:ℝ)*H*K*A^q := by
      apply Finset.sum_le_sum
      intro i hi
      have hiLt : i < q+1 := Finset.mem_range.mp hi
      have hiq : i ≤ q := by omega
      have hjq : q-i ≤ k := by omega
      have hfi := hf i (hiq.trans hq)
      have hgi := hg (q-i) hjq
      have hm := mul_le_mul hfi hgi (abs_nonneg _) (mul_nonneg hH (pow_nonneg hA i))
      have hchoose : 0 ≤ (q.choose i:ℝ) := by positivity
      have hpow : A^i*A^(q-i)=A^q := by
        rw [← pow_add,show i+(q-i)=q by omega]
      rw [abs_mul,abs_mul,abs_of_nonneg hchoose]
      calc
        _ ≤ (q.choose i:ℝ)*((H*A^i)*(K*A^(q-i))) := by
          convert mul_le_mul_of_nonneg_left hm hchoose using 1 <;> ring
        _ = _ := by rw [show (q.choose i:ℝ)*((H*A^i)*(K*A^(q-i)))=
            (q.choose i:ℝ)*H*K*(A^i*A^(q-i)) by ring,hpow]
    _ = (2:ℝ)^q*H*K*A^q := by
      have hsum : (∑ i ∈ Finset.range (q+1), (q.choose i:ℝ))=(2:ℝ)^q := by
        exact_mod_cast Nat.sum_range_choose q
      rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,hsum]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq)
        (mul_nonneg (mul_nonneg hH hK) (pow_nonneg hA q))
      convert hm using 1 <;> ring

#print axioms scalarJetBound.add
#print axioms scalarJetBound.deriv
#print axioms scalarJetBound.mul
end
end AiMath.Quantum.Hamming
