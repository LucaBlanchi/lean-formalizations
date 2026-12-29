module
public import Proofs.Bottom
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

theorem tree_strip (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ Icc (tree k) (tree k + C), symDegree k (x/k) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 6 (512*C+1))
  have hb : (6:ℝ) ≤ B := (le_max_left _ _).trans hB.le
  have hp : (0:ℝ) < B := by linarith
  let T := 10000000000000000 + 20*B + (B:ℝ)^2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T^2))] with k hk
  let D := √(k:ℝ)
  have he : D^2 = k := Real.sq_sqrt (by positivity)
  have hh : T ≤ D := Real.le_sqrt_of_sq_le hk
  unfold T at hh
  have hD : 10000000000000000 ≤ D := by linarith [sq_nonneg (B:ℝ)]
  have hs : 20*B ≤ D := by linarith [sq_nonneg (B:ℝ)]
  have hd : 100000000 ≤ (k:ℝ) := by nlinarith
  let n := ⌈D/100000⌉₊
  let M := ⌈64*D⌉₊
  let R := ⌊(k:ℝ)/(2*B)⌋₊
  have hm : 64*D ≤ M := Nat.le_ceil _
  have hn : D/100000 ≤ n := Nat.le_ceil _
  have hlog : 100*log k ≤ (levels n).N := by
    have dd : 0 < D := by linarith
    have hl := log_le_sub_one_of_pos (sqrt_pos.mpr dd)
    rw [log_sqrt dd.le] at hl
    have eq : log D = log k / 2 := log_sqrt (by positivity)
    have ht : 100000000 ≤ √D := by rw [Real.le_sqrt (by norm_num) dd.le];linarith
    change 100*log k ≤ ((n + 24 : ℕ):ℝ)
    push_cast
    nlinarith [sq_sqrt dd.le]
  have hu : (n:ℝ) < D/100000 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm' : (M:ℝ) < 64*D + 1 := Nat.ceil_lt_add_one (by linarith)
  have hdig : (digits n:ℝ) ≤ D/10000 := by
    change ((4 * (n+24) + 4 : ℕ) : ℝ) ≤ D/10000
    push_cast
    linarith
  have hr : (R:ℝ)*(2*B) ≤ k := (le_div_iff₀ (by positivity : 0 < 2*(B:ℝ))).mp
    (Nat.floor_le (by positivity))
  have hr' : (k:ℝ) < ((R:ℝ)+1)*(2*B) :=
    (div_lt_iff₀ (by positivity : 0 < 2*(B:ℝ))).mp (Nat.lt_floor_add_one _)
  have e : (k:ℝ) ≤ 4*R*B := by nlinarith
  have deg : R*B + ((2*digits n+3)*(M*2)+6) ≤ k := by
    have aux := mul_le_mul (show 2*(digits n:ℝ)+3 ≤ D/1000 by linarith)
      (show (M:ℝ)*2 ≤ 130*D by linarith) (by positivity) (by linarith)
    have : (R:ℝ)*B + ((2*(digits n:ℝ)+3)*(M*2)+6) ≤ k := by linarith
    exact_mod_cast this
  intro x hx
  exact bottom_realization B M n R hlog hd hb hs hm (by linarith)
    (by change 20 * _ ≤ D; push_cast at hdig ⊢; linarith) e deg x
    ⟨hx.1,by linarith [hx.2,le_max_right (6:ℝ) (512*C+1)]⟩

/-- All sufficiently large degrees, with only the upper boundary layer left. -/
theorem through_tree :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ Icc (tree k / k) (1 - C / k), symDegree k x := by
  obtain ⟨C,hC,h⟩ := interior
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tree_strip C,eventually_gt_atTop 0] with k h1 h2 hk
  intro x hx
  have hp : 0 < (k:ℝ) := by positivity
  rcases le_total ((tree k + C)/k) x with hl|hl
  · exact (h1.2.2 x ⟨hl,hx.2⟩).sym
  have hh := h2 (x*k) ⟨(div_le_iff₀ hp).mp hx.1,(le_div_iff₀ hp).mp hl⟩
  rwa [mul_div_cancel_right₀ _ hp.ne'] at hh

end
end SpectralRadii.Walk
