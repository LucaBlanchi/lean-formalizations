module

public import Proofs.Lag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pulse with a permanent plateau gives a common readout for unequal delays. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers Filter Topology
open scoped Classical
variable {X A W : Type} [Fintype W] {S : Stage W} {f x h a b : ℝ} {L T n : ℕ}

def rise (x : ℝ) := if x ≤ 3 then wave 0 x else 1
def ramp (L : ℕ) (a : ℝ) : Signal := fun t => rise (time L a t)
def Jet.rising (J : Jet S f b) (x h : ℝ) := if x ≤ 3 then J.trajectory x h else J.v

theorem rise_high (hx : 2 ≤ x) : rise x = 1 := by
  unfold rise;split
  · exact wave_one hx (by linarith)
  rfl

theorem rising_high (J : Jet S f b) (hx : 2 < x) : J.rising x h = J.v := by
  unfold Jet.rising;split
  next hh =>
    have he : (pulse : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [Ioo_mem_nhds hx (show x < 4 by linarith)] with y hy
      simpa [wave] using wave_one hy.1.le hy.2.le
    have hz (m : ℕ) (hm : m ≠ 0) : wave m x = 0 := by
      simpa [wave,hm,iteratedDeriv_const] using (he.iteratedDeriv m).eq_of_nhds
    simp [Jet.trajectory,Jet.combine,coeff,hz 1 (by decide),hz 2 (by decide),
      hz 3 (by decide),wave_one hx.le (show x ≤ 4 by linarith)]
  rfl

theorem ramp_zero (L : ℕ) {t : ℕ} (ht : (t:ℝ) ≤ a) :
    ramp L a t = 0 := by
  have hx : time L a t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)
  rw [ramp,rise,ite_eq_left (by linarith),wave_out _ (Or.inl (by linarith))]

theorem ramp_one (hL : 0 < L) {t : ℕ} (ht : a + 2*L ≤ (t:ℝ)) :
    ramp L a t = 1 := by
  apply rise_high
  rw [time,← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ) < L)]
  linarith

theorem ramp_power (L T : ℕ) : power T (ramp L 0) ≤ T := by
  calc
    _ ≤ ∑ _ ∈ range T,(1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold ramp rise
      split
      · rw [wave,iteratedDeriv_zero]
        nlinarith [(pulse.nonneg : 0 ≤ pulse (time L 0 i)),(pulse.le_one : pulse (time L 0 i) ≤ 1)]
      simp
    _ = _ := by simp

theorem Jet.rise_errors (J : Jet S f b) (hf : |f|=1) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b*h) (hb' : b*h ≤ 1/2) (x : ℝ) :
    mag ((S.act (rise x,J.rising x h)).2 - J.rising (x+h) h) ≤ J.memCost*h^4 ∧
    |(S.act (rise x,J.rising x h)).1 - f * rise (x-b*h)| ≤ J.outCost*h^3 := by
  by_cases hx : x ≤ 5/2
  · simp only [rise,rising,ite_eq_left (show x ≤ 3 by linarith),ite_eq_left (show x+h ≤ 3 by linarith),
      ite_eq_left (show x-b*h ≤ 3 by linarith)]
    exact ⟨J.memory_error x hh,J.scalar_error x hf hh⟩
  rw [rise_high (by linarith : 2 ≤ x),rising_high _ (by linarith : 2 < x),
    rising_high _ (by linarith : 2 < x+h),rise_high (by linarith : 2 ≤ x-b*h),J.base]
  simp only [sub_self,mul_one,abs_zero,mag,zero_dot,Real.sqrt_zero]
  exact ⟨mul_nonneg J.memCost_nonneg (by positivity),mul_nonneg J.outCost_nonneg (by positivity)⟩

theorem Jet.rise_zero (J : Jet S f b) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b*h) (hb' : b*h ≤ 1/2) (hx : x < 1 ∨ 5 < x)
    (hy : x+h < 1 ∨ 5 < x+h) :
    S.act (rise x,J.rising x h) = (f * rise (x-b*h),J.rising (x+h) h) := by
  rcases hx with hx|hx
  · have hy' : x+h < 1 := by rcases hy with he|he <;>linarith
    simp only [rise,rising,ite_eq_left (show x ≤ 3 by linarith),ite_eq_left (show x+h ≤ 3 by linarith),
      ite_eq_left (show x-b*h ≤ 3 by linarith),wave_out _ (Or.inl hx),J.traj_out (Or.inl hx),
      wave_out _ (Or.inl (show x-b*h < 1 by linarith)),J.traj_out (Or.inl hy'),mul_zero]
    exact map_zero _
  rw [rise_high (by linarith : 2 ≤ x),rising_high _ (by linarith : 2 < x),
    rising_high _ (by linarith : 2 < x+h),rise_high (by linarith : 2 ≤ x-b*h),J.base,mul_one]

end DirectProduct.Clock
