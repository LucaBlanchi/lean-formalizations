module

public import Proofs.ComplexTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A separable Fourier test for overlaps on disjoint halves. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

/-- Each branch receives only its own half, with an arbitrary contraction between them. -/
def fixedPartition (A : Type) : Model (A ⊕ A) :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W) (u v : Cube A → W → ℂ)
      (M : (W → ℂ) →ₗ[ℂ] (W → ℂ)),
    complexBatch A W q u ∧ complexBatch A W q v ∧ (∀ z, overlap (M z) (M z) ≤ overlap z z) ∧
    p = fun x => overlap (u (x ∘ Sum.inl)) (M (v (x ∘ Sum.inr)))

def twoCopies {A : Type} (g : Signal A) : Signal (A ⊕ A) :=
  fun x => g (x ∘ Sum.inl) * g (x ∘ Sum.inr)

namespace Partition
variable {A W : Type} [Fintype W] [Fintype A] {q : ℕ}

def test (w : Signal A) (p : Signal (A ⊕ A)) : ℝ :=
  ∑ x, w x * ∑ y, w y * p (Sum.elim x y)

def weighted (w : Signal A) (u : Cube A → W → ℂ) := ∑ x, (w x:ℂ) • u x

theorem weighted_overlap (w : Signal A) (u : Cube A → W → ℂ) (v : W → ℂ) :
    overlap (weighted w u) v = ∑ x, w x * overlap (u x) v := by
  simp only [overlap,weighted,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.re_sum,
    Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,sum_mul,← sum_add_distrib]
  rw [sum_comm]
  simp [mul_sum,mul_add,mul_assoc]

theorem overlap_comm (u v : W → ℂ) : overlap u v = overlap v u := by simp [overlap,mul_comm]

theorem weighted_norm (w : Signal A) (hw : ∀ p : Path A q, |∑ x, w x * phase p x| ≤ 1)
    {u : Cube A → W → ℂ} (hu : complexBatch A W q u) :
    overlap (weighted w u) (weighted w u) ≤ 1 := by
  obtain ⟨v,p,U,hv,he⟩ := hu
  let c (i : W) := ∑ x, w x * phase (p i) x
  have eq : weighted w u = U.act (fun i => (c i : ℂ)*v i) := by
    unfold weighted
    simp only [he,← map_smul,← map_sum]
    apply congrArg U.act
    funext i
    simp [c,Finset.sum_apply,sum_mul,mul_assoc]
  rw [eq,U.preserve,← hv]
  refine sum_le_sum fun i _ => ?_
  have h : (c i)^2 ≤ 1 := by
    have hc : |c i| ≤ 1 := hw (p i)
    simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (v i).re),
    mul_le_mul_of_nonneg_right h (sq_nonneg (v i).im)]

theorem test_bound (w : Signal A) (hw : ∀ p : Path A q, |∑ x, w x * phase p x| ≤ 1)
    {p : Signal (A ⊕ A)} (h : fixedPartition A q p) : |test w p| ≤ 1 := by
  induction h with
  | pure h =>
    obtain ⟨W,inst,u,v,M,hu,hv,hm,rfl⟩ := h
    have eq : test w (fun x => overlap (u (x ∘ Sum.inl)) (M (v (x ∘ Sum.inr)))) =
        overlap (weighted w u) (M (weighted w v)) := by
      rw [weighted_overlap]
      refine sum_congr rfl fun x _ => ?_
      rw [overlap_comm (u x)]
      have e : M (weighted w v) = weighted w (fun y => M (v y)) := by
        simp [weighted,map_sum]
      rw [e,weighted_overlap]
      exact congrArg (w x * ·) (sum_congr rfl fun y _ =>
        congrArg (w y * ·) (overlap_comm (u x) (M (v y))))
    rw [eq,← split_inner]
    refine (inner_cs _ _).trans ?_
    rw [split_inner,split_inner]
    have h₁ := Real.sqrt_le_sqrt (weighted_norm w hw hu)
    have h₂ := Real.sqrt_le_sqrt ((hm _).trans (weighted_norm w hw hv))
    simpa using mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  | average a ha hs p _ ih =>
    have eq : test w (fun x => ∑ i, a i * p i x) = ∑ i, a i * test w (p i) := by
      unfold test
      simp only [mul_sum]
      conv => rhs; rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs.le)
    exact sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (ha i)]
      exact mul_le_of_le_one_right (ha i) (ih i)

theorem loss_bound (w g : Signal A) (hw : ∀ p : Path A q, |∑ x, w x * phase p x| ≤ 1)
    {b : ℝ} (hb : 0 < b) (h : fixedPartition A q (fun x => twoCopies g x / b)) :
    (∑ x, w x * g x)^2 ≤ b := by
  have eq : test w (fun x => twoCopies g x / b) = (∑ x, w x * g x)^2 / b := by
    unfold test twoCopies
    rw [sq,sum_mul,sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,mul_sum,sum_div]
    refine sum_congr rfl fun y _ => ?_
    change w x * (w y * (g x * g y / b)) = w x * g x * (w y * g y) / b
    ring
  have ht := test_bound w hw h
  rw [eq] at ht
  exact (div_le_one hb).mp ((le_abs_self _).trans ht)

end Partition
end WeakQueries
