module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compactly supported scalar packet with uniform Taylor bounds. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Filter Topology Set
open scoped ContDiff

def pulse : ContDiffBump (3:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def wave (m : ℕ) := iteratedDeriv m (pulse : ℝ → ℝ)

theorem wave_succ (m : ℕ) : wave (m+1) = deriv (wave m) := iteratedDeriv_succ

theorem wave_smooth (m : ℕ) : ContDiff ℝ ∞ (wave m) := by
  induction m with
  | zero => simpa [wave] using pulse.contDiff (n:=⊤)
  | succ m ih => rw [wave_succ];exact ContDiff.deriv' (by simpa using ih)

theorem wave_derivs (m n : ℕ) : iteratedDeriv n (wave m) = wave (m+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih,← Nat.add_assoc,wave_succ]

theorem wave_out (m : ℕ) {x : ℝ} (h : x < 1 ∨ 5 < x) : wave m x = 0 := by
  have hh : (pulse : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    have e : 2 < dist x 3 := by
      rw [Real.dist_eq,lt_abs];rcases h with h|h <;> first | left;linarith | right;linarith
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds e)] with t ht
    exact pulse.zero_of_le_dist (le_of_lt ht)
  simpa [wave] using (hh.iteratedDeriv m).eq_of_nhds

theorem wave_one {x : ℝ} (h₁ : 2 ≤ x) (h₂ : x ≤ 4) : wave 0 x = 1 := by
  rw [wave,iteratedDeriv_zero]
  apply pulse.one_of_mem_closedBall
  change dist x 3 ≤ 1
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

theorem wave_bound (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ x, |wave m x| ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=5)).exists_bound_of_continuousOn
    (wave_smooth m).continuous.continuousOn
  refine ⟨|K|+1,by positivity,fun x => ?_⟩
  by_cases h : x ∈ Icc (1:ℝ) 5
  · rw [←Real.norm_eq_abs]
    exact (hK x h).trans (by linarith [le_abs_self K])
  rw [wave_out m (by by_cases a : x < 1; exact Or.inl a; exact Or.inr (lt_of_not_ge fun b => h ⟨le_of_not_gt a,b⟩)),abs_zero]
  positivity

def B (m : ℕ) := (wave_bound m).choose
theorem B_pos (m : ℕ) : 0 < B m := (wave_bound m).choose_spec.1
theorem wave_le (m : ℕ) (x : ℝ) : |wave m x| ≤ B m := (wave_bound m).choose_spec.2 x

def approx (m : ℕ) (x h : ℝ) : ℕ → ℝ
  | 0 => wave m x
  | n+1 => approx m x h n + h^(n+1)*wave (m+(n+1)) x / (n+1).factorial

theorem approx_eq (m n : ℕ) (x y : ℝ) (hne : x ≠ y) :
    taylorWithinEval (wave m) n (uIcc x y) x y = approx m x (y-x) n := by
  induction n with
  | zero => rw [taylor_within_zero_eval,approx]
  | succ n ih =>
    have hc : ContDiffAt ℝ (n+1 : ℕ) (wave m) x :=
      ((wave_smooth m).of_le (by simp)).contDiffAt
    rw [taylorWithinEval_succ,ih,approx,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hc left_mem_uIcc,
      wave_derivs,Nat.factorial_succ]
    push_cast
    simp only [smul_eq_mul]
    ring

theorem approx_zero (m n : ℕ) (x : ℝ) : approx m x 0 n = wave m x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [approx,ih]

theorem taylor_wave (m n : ℕ) (x h : ℝ) :
    |wave m (x+h) - approx m x h n| ≤ B (m+(n+1))*|h|^(n+1) := by
  by_cases hh : h=0
  · simp [hh,approx_zero]
  have e : x ≠ x+h := by intro e;apply hh;linarith
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) e
    ((wave_smooth m).of_le (by simp)).contDiffOn
  rw [approx_eq m n _ _ e,add_sub_cancel_left,wave_derivs] at hy
  rw [hy,abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1).factorial)]
  refine (div_le_self (by positivity) ?_).trans (mul_le_mul_of_nonneg_right (wave_le _ _) (by positivity))
  exact_mod_cast Nat.factorial_pos _

end DirectProduct.Clock
