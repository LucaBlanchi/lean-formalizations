module

public import Matrices.BinaryInversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

@[expose] public section


namespace Matrices
open Filter Finset Real
open scoped Topology ArithmeticFunction.Moebius
noncomputable section

def normalizedSum (n : ℕ) (f : ℝ → ℝ) (X : ℝ) := f X / X^n

structure PowerLimit (n : ℕ) (f : ℝ → ℝ) (L : ℝ) : Prop where
  vanish : ∀ X, X < 1 → f X = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, |normalizedSum n f X| ≤ C
  limit : Tendsto (normalizedSum n f) atTop (𝓝 L)

variable {n d : ℕ} {f : ℝ → ℝ} {L : ℝ}

theorem scaleSum_tsum (hn : 0 < n) (hf : ∀ X, X < 1 → f X = 0)
    (w : ℕ → ℝ) (X : ℝ) :
    normalizedSum n (scaleSum w f) X =
      ∑' a : ℕ, w a / (a:ℝ)^n * normalizedSum n f (X/a) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊)]
  · unfold normalizedSum scaleSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpos : (0:ℝ) < a := by exact_mod_cast (show 0 < a from (Finset.mem_Icc.mp ha).1)
    rw [div_pow,div_div_eq_mul_div]
    field_simp
  · intro a ha
    by_cases h : a = 0
    · simp [h,zero_pow hn.ne']
    have hp : (0:ℝ) < a := by positivity
    have he : X < a := lt_of_not_ge (fun hx => ha (Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr h,Nat.le_floor hx⟩))
    simp [normalizedSum,hf _ ((div_lt_one hp).mpr he)]

theorem PowerLimit.scale (h : PowerLimit n f L) (hn : 0 < n) (w : ℕ → ℝ)
    (hw : Summable (fun a : ℕ => |w a / (a:ℝ)^n|)) :
    PowerLimit n (scaleSum w f) ((∑' a : ℕ, w a / (a:ℝ)^n) * L) := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  let bound := fun a : ℕ => |w a / (a:ℝ)^n| * C
  have hs : Summable bound := hw.mul_right C
  let g := fun X : ℝ => fun a : ℕ => w a / (a:ℝ)^n * normalizedSum n f (X/a)
  have he : normalizedSum n (scaleSum w f) = fun X => ∑' a, g X a :=
    funext (scaleSum_tsum hn h.vanish w)
  have hg (X : ℝ) (a : ℕ) : ‖g X a‖ ≤ bound a := by
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  refine ⟨fun _ hx => scaleSum_vanish _ _ hx,?_,?_⟩
  · refine ⟨∑' a, bound a,tsum_nonneg (fun a => mul_nonneg (abs_nonneg _) hC),fun X => ?_⟩
    rw [he,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hs.of_norm_bounded (hg X)).norm).trans
      ((hs.of_norm_bounded (hg X)).norm.tsum_le_tsum (hg X) hs)
  · rw [he,← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence (f := g) hs ?_ (Eventually.of_forall hg)
    intro a
    by_cases ha : a = 0
    · simp [g,ha,zero_pow hn.ne']
    have hp : (0:ℝ) < a := by positivity
    exact (h.limit.comp (tendsto_id.atTop_div_const hp)).const_mul _

def realZetaNat (s : ℕ) := ∑' a : ℕ, 1 / (a:ℝ)^s

theorem power_scale_weight (hd : d < n) (a : ℕ) :
    (a:ℝ)^d / (a:ℝ)^n = 1 / (a:ℝ)^(n-d) := by
  by_cases ha : a = 0
  · simp [ha,zero_pow (show n ≠ 0 by omega),zero_pow (show n-d ≠ 0 by omega)]
  have hp : (a:ℝ) ≠ 0 := by positivity
  rw [pow_sub₀ _ hp hd.le]
  field_simp

theorem PowerLimit.forward (h : PowerLimit n f L) (hd : d+1 < n) :
    PowerLimit n (scaleSum (fun a => (a:ℝ)^d) f) (realZetaNat (n-d) * L) := by
  unfold realZetaNat
  simp_rw [← power_scale_weight (show d < n by omega)]
  apply h.scale (by omega)
  apply (Real.summable_one_div_nat_pow.mpr (show 1 < n-d by omega)).congr
  intro a
  rw [power_scale_weight (show d < n by omega),abs_of_nonneg (by positivity)]

theorem PowerLimit.inverse (h : PowerLimit n f L) (hd : d+1 < n) :
    ∃ c : ℝ, PowerLimit n (scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^d) f) c := by
  refine ⟨_,h.scale (by omega) _ ?_⟩
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    _ (Real.summable_one_div_nat_pow.mpr (show 1 < n-d by omega))
  intro a
  rw [mul_div_assoc,power_scale_weight (show d < n by omega),abs_mul]
  have hp : 0 ≤ 1 / (a:ℝ)^(n-d) := by positivity
  rw [abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a)))

end
end Matrices
