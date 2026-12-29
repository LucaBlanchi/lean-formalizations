module

public import Proofs.Defect

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter
noncomputable section

theorem value_abs {u : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ M) : |value u| ≤ M := by
  obtain ⟨m,hm⟩ := h.exists
  let v n := if |u n| ≤ M then u n else u m
  rw [value_eventual (v:=v) (h.mono (fun n hn => (ite_eq_left hn).symm)),← Real.norm_eq_abs]
  apply value_bound
  intro n
  rw [Real.norm_eq_abs]
  unfold v
  split
  · assumption
  · exact hm

variable {G : Type} [Group G] {f : G → ℝ} {D : ℝ}

theorem powers_bound (b : deviation f D) (x : G) (k : ℕ) :
    |f (x^(k+1)) - ((k:ℝ)+1) * f x| ≤ k*D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),Nat.cast_succ]
    have h := b (x^(k+1)) x
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp ih).1,(abs_le.mp ih).2])

def averagePower (f : G → ℝ) (x : G) (n : ℕ) := f (x^(n+1)) / ((n:ℝ)+1)

def homog (f : G → ℝ) (x : G) := value (averagePower f x)

theorem homog_bound (b : deviation f D) (x : G) : |homog f x - f x| ≤ D := by
  change |value _ - _| ≤ _
  rw [← value_const (f x),← map_sub]
  apply value_abs
  apply Eventually.of_forall
  intro n
  change |f (x^(n+1)) / ((n:ℝ)+1) - f x| ≤ D
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact le_trans (powers_bound b x n) (by linarith [b.nonneg])

theorem homog_deviation (b : deviation f D) : deviation (homog f) (4*D) := by
  intro x y
  have e := b x y
  have a := homog_bound b x
  have c := homog_bound b y
  have t := homog_bound b (x*y)
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,
    (abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp c).1,(abs_le.mp c).2,
    (abs_le.mp t).1,(abs_le.mp t).2])

theorem homog_on {x : G} (h : ∀ n : ℕ, f (x^n) = n * f x) : homog f x = f x := by
  refine (value_eventual (v:=fun _ => f x) ?_).trans (value_const _)
  apply Eventually.of_forall
  intro n
  rw [averagePower,h,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]

theorem homog_homogeneous (b : deviation f D) : homogeneous (homog f) := by
  intro x k
  cases k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    apply small_of_linear _ |f 1|
    intro N
    change |(N:ℝ) • value (averagePower f 1)| ≤ _
    rw [← map_smul]
    apply value_abs
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [Pi.smul_apply,smul_eq_mul,averagePower,one_pow,← mul_div_assoc,
      abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
    have hp : 0 < (n:ℝ)+1 := by positivity
    rw [abs_of_pos hp,div_le_iff₀ hp,mul_comm |f 1|]
    exact mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ (n:ℝ)+1 by exact (Nat.cast_le.mpr hn).trans (by linarith)) (abs_nonneg _)
  | succ k =>
    apply sub_eq_zero.mp
    apply small_of_linear _ (k*D)
    intro N
    rw [Nat.cast_succ]
    change |(N:ℝ) • (value _ - ((k:ℝ)+1) • value _)| ≤ _
    rw [← map_smul,← map_sub,← map_smul]
    apply value_abs
    filter_upwards [eventually_ge_atTop N] with n hn
    have hp : 0 < (n:ℝ)+1 := by positivity
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,averagePower,
      ← mul_div_assoc,← sub_div,abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
    rw [abs_of_pos hp,div_le_iff₀ hp,← pow_mul,Nat.mul_comm, pow_mul,mul_comm ((k:ℝ)*D)]
    exact mul_le_mul (show (N:ℝ) ≤ (n:ℝ)+1 by exact (Nat.cast_le.mpr hn).trans (by linarith)) (powers_bound b _ _)
      (abs_nonneg _) hp.le

end
end ZeroSeminorm.Digits
