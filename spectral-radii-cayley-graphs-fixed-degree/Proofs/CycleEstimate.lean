module
public import Proofs.Cycle
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

variable {n : ℕ} {w y : ℝ}

/-- Select a root continuously on a compact window. -/
theorem parameter_root {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : Window d × Icc (0:ℝ) (1/2) => F p.1 p.2))
    (hex : ∀ w ∈ Window d, ∃ t ∈ Icc (0:ℝ) (1/2), F w t = 0)
    (hu : ∀ w ∈ Window d, ∀ t ∈ Icc (0:ℝ) (1/2), ∀ u ∈ Icc (0:ℝ) (1/2),
      F w t = 0 → F w u = 0 → t = u) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Window d) ∧
      ∀ w ∈ Window d, r w ∈ Icc (0:ℝ) (1/2) ∧ F w (r w) = 0 := by
  choose! r hr he using hex
  refine ⟨r,?_,fun w hw => ⟨hr w hw,he w hw⟩⟩
  let g : Window d → Icc (0:ℝ) (1/2) := fun x => ⟨r x,hr _ x.property⟩
  have hh : Continuous g := by
    refine continuous_root (fun (w : Window d) (t : Icc (0:ℝ) (1/2)) => F w t) hc g ?_
    intro x t
    exact ⟨fun h => Subtype.ext (hu _ x.property _ (hr _ x.property) _ t.property
      (he _ x.property) h),fun h => by rw [← h]; exact he _ x.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hh

def cycleEq (n : ℕ) (w y : ℝ) :=
  y*(1+y^n) - w*(1-y^2)*(1-y^n)

theorem cycle_param (n : ℕ) (hn : n ≠ 0) (hd : 100000000 ≤ d) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Window d) ∧
     ∀ w ∈ Window d, 0 < r w ∧ r w ≤ 1/2 ∧
       (1-(r w)^2)*(1-(r w)^n) = w⁻¹*r w*(1+(r w)^n) := by
  have hc : Continuous (fun p : Window d × Icc (0:ℝ) (1/2) => cycleEq n p.1 p.2) := by
    unfold cycleEq
    fun_prop
  have hex (w : ℝ) (hw : w ∈ Window d) : ∃ t ∈ Icc (0:ℝ) (1/2), cycleEq n w t = 0 := by
    have wp := window_pos (by linarith : 0 < d) hw
    have wu := window_small hd hw
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
      (show ContinuousOn (cycleEq n w) _ from (by unfold cycleEq;fun_prop))
      (show (0:ℝ) ∈ Icc (cycleEq n w 0) (cycleEq n w (1/2)) by
        constructor
        · simp [cycleEq,hn,wp.le]
        · unfold cycleEq
          nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n,
            mul_nonneg wp.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n)])
    exact ⟨t,ht,he⟩
  have hu (w : ℝ) (hw : w ∈ Window d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2))
      (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/2)) (h : t < u) : cycleEq n w t < cycleEq n w u := by
    have wp := window_pos (by linarith : 0 < d) hw
    have h1 := pow_le_pow_left₀ ht.1 h.le n
    have h2 : u^n ≤ 1 := pow_le_one₀ hu.1 (by linarith [hu.2])
    unfold cycleEq
    have e1 : t*(1+t^n) < u*(1+u^n) :=
      (mul_lt_mul_of_pos_right h (by linarith [pow_nonneg ht.1 n] : 0 < 1+t^n)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) hu.1)
    have e2 : w*(1-u^2)*(1-u^n) ≤ w*(1-t^2)*(1-t^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [ht.1]) wp.le)
        (by linarith) (by linarith) (mul_nonneg wp.le (by nlinarith [ht.1,ht.2]))
    linarith
  obtain ⟨r,hc',hr⟩ := parameter_root hc hex (by
    intro w hw t ht u hu' ht' hu''
    rcases lt_trichotomy t u with h|h|h
    · exact ((hu w hw t ht u hu' h).ne (ht'.trans hu''.symm)).elim
    · exact h
    · exact ((hu w hw u hu' t ht h).ne (hu''.trans ht'.symm)).elim)
  refine ⟨r,hc',?_⟩
  intro w hw
  obtain ⟨⟨ht,ht'⟩,he⟩ := hr _ hw
  have wp := window_pos (by linarith : 0 < d) hw
  refine ⟨ht.lt_of_ne (by intro h; rw [← h] at he; simp [cycleEq,hn,wp.ne'] at he),ht',?_⟩
  unfold cycleEq at he
  symm
  apply mul_left_cancel₀ wp.ne'
  rw [← mul_assoc,← mul_assoc, mul_inv_cancel₀ wp.ne',one_mul]
  linarith

theorem cycle_bounds (hn : 3 ≤ n) (hw : 0 < w) (hu : w ≤ 1/1000) (hnw : n*w ≤ 1/2)
    (hy : 0 < y) (hy' : y ≤ 1/2)
    (he : (1-y^2)*(1-y^n) = w⁻¹*y*(1+y^n)) :
    w^(n-1)/8 ≤ y⁻¹+y-w⁻¹ - 2*rho w ∧ y⁻¹+y-w⁻¹ - 2*rho w ≤ 2*w^(n-1) := by
  let z := y⁻¹-y-w⁻¹
  have hpow : y^(n-1)*y = y^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have heq : z * (1 + y^n) = 2*y^(n-1)*(1-y^2) := by
    apply mul_right_cancel₀ hy.ne'
    unfold z
    linear_combination he + (1+y^n) * inv_mul_cancel₀ hy.ne' - 2*(1-y^2)*hpow
  have hn1 : y^n ≤ 1 := pow_le_one₀ hy.le (by linarith)
  have hlo : y^(n-1)/2 ≤ z := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+y^n)
    rw [heq]
    have h2 : 1/2 ≤ 1-y^2 := by nlinarith
    nlinarith [pow_nonneg hy.le (n-1),mul_le_mul_of_nonneg_left hn1 (pow_nonneg hy.le (n-1)),
      mul_le_mul_of_nonneg_left h2 (pow_nonneg hy.le (n-1))]
  have z0 : 0 ≤ z := (by positivity : 0 ≤ y^(n-1)/2).trans hlo
  have hi : z ≤ 2*y^(n-1) := by
    nlinarith [mul_nonneg z0 (pow_nonneg hy.le n),mul_nonneg (pow_nonneg hy.le (n-1)) (sq_nonneg y)]
  have yh : y + (z+y)*w*y = w := by
    unfold z
    linear_combination w * inv_mul_cancel₀ hy.ne' - y * inv_mul_cancel₀ hw.ne'
  have yw : y ≤ w := by nlinarith [mul_nonneg (mul_nonneg (add_nonneg z0 hy.le) hw.le) hy.le]
  have small : z + y ≤ 1 := by
    linarith [pow_le_pow_of_le_one hy.le (by linarith : y ≤ 1) (show 1 ≤ n-1 by omega),pow_one y]
  have yl : w*(1-w) ≤ y := by nlinarith [mul_le_mul_of_nonneg_right small (mul_nonneg hw.le hy.le)]
  have bn : 1/2 ≤ (1-w)^(n-1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -w by linarith) (n-1)
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,← sub_eq_add_neg] at h
    linarith
  have hlow : w^(n-1)/2 ≤ y^(n-1) := by
    have h := pow_le_pow_left₀ (mul_nonneg hw.le (by linarith)) yl (n-1)
    rw [mul_pow] at h
    nlinarith [mul_le_mul_of_nonneg_left bn (pow_nonneg hw.le (n-1))]
  have er : (rho w-y) * (w⁻¹+rho w+y) = y*z := by
    unfold z
    linear_combination rho_eq w - mul_inv_cancel₀ hy.ne'
  have rp := rho_pos w
  have hs : 4*y ≤ w⁻¹+rho w+y := by
    have h : 2 ≤ w⁻¹ := by rw [← one_div,le_div_iff₀ hw];linarith
    linarith
  have ne : 0 ≤ rho w-y := nonneg_of_mul_nonneg_left (er.symm ▸ mul_nonneg hy.le z0)
    (by positivity : 0 < w⁻¹+rho w+y)
  have close : 4*(rho w-y) ≤ z := by
    apply le_of_mul_le_mul_right _ hy
    nlinarith [mul_le_mul_of_nonneg_left hs ne]
  have e : y⁻¹+y-w⁻¹ - 2*rho w = z - 2*(rho w-y) := by unfold z; ring
  rw [e]
  constructor <;> linarith [pow_le_pow_left₀ hy.le yw (n-1)]

end
end SpectralRadii.Walk
