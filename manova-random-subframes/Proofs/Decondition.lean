module

public import Proofs.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {p : ℝ}
theorem E_pop (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    E p (@pop ι _) = Fintype.card ι * p := by
  have he (i : ι) : E p (fun b => if b i then 1 else 0) = p := by
    rw [←E_smooth p i]
    simp [E_const]
  conv_lhs => arg 2;ext b;rw [pop_sum]
  rw [E_sum]
  simp [he]

theorem jump_pop (i : ι) (b : Bits ι) :
    pop (update b i true) - pop (update b i false) = 1 := by
  rw [pop_sum,pop_sum,←sum_sub_distrib,sum_eq_single i]
  · simp
  · intro j _ hj;simp [update_of_ne hj]
  · simp

theorem var_pop (hp : Density p) (h : Fintype.card ι * p = k) :
    E p (fun b : Bits ι => (pop b-k)^2) ≤ k := by
  let f (b : Bits ι) := pop b-k
  have hm : E p f = 0 := by unfold f;rw [E_sub,E_pop,E_const,h,sub_self]
  have hc : mean p (fun b => (f b:ℂ)) = 0 := by
    simpa only [mean,E,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using
      congrArg Complex.ofReal hm
  have hj (i : ι) (b : Bits ι) : jump i (fun b => (f b:ℂ)) b = 1 := by
    rw [jump,←Complex.ofReal_sub]
    unfold f;rw [sub_sub_sub_cancel_right,jump_pop,Complex.ofReal_one]
  have he := efron_stein hp (fun b => (f b:ℂ))
  rw [hc] at he
  simp only [hj,norm_one,one_pow,E_const,sum_const,card_univ,nsmul_eq_mul,mul_one,norm_zero,
    zero_pow (by decide : (2:ℕ)≠0),zero_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  apply he.trans
  rw [mul_comm _ (Fintype.card ι:ℝ),←mul_assoc,h]
  nlinarith [hp.1,Nat.cast_nonneg (α:=ℝ) k]

variable [Nonempty ι] {w : ι → ℝ} {f : Finset ι → ℝ}
theorem Controlled.fixed (hc : Controlled w f) (hw : ∀ i, 0 ≤ w i)
    (hk : k < Fintype.card ι) (hk0 : 0 < k) (hp : Density p) (h : Fintype.card ι * p = k) :
    |E p (fun b => f (support b)) - ave f k| ≤ 24 * ((∑ i, w i)/Fintype.card ι) := by
  let c := 24 * ((∑ i, w i)/Fintype.card ι)
  have hc' : 0 ≤ c := mul_nonneg (by norm_num)
    (div_nonneg (sum_nonneg fun i _ => hw i) (Nat.cast_nonneg _))
  let r (b : Bits ι) := ave f (support b).card - ave f k - dStep (ave f) k * (pop b-k)
  have he : E p r = E p (fun b => f (support b)) - ave f k := by
    unfold r
    rw [E_sub,E_sub,E_const,E_mul,E_sub,E_pop,E_const,h,sub_self,mul_zero,sub_zero,bern_ave]
  rw [←he]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hk0 : (0:ℝ) < k)
  apply (mul_le_mul_of_nonneg_left (show |E p r| ≤ E p (fun b => |r b|) from by
    unfold E;apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun b _ => by rw [abs_mul,abs_of_nonneg (mass_pos hp b)]) (Nat.cast_nonneg k)).trans
  rw [←E_mul]
  have hb (b : Bits ι) : (k:ℝ)*|r b| ≤ c*(pop b-k)^2 := by
    unfold r
    rw [mul_comm (dStep _ _)]
    exact hc.remainder hk (card_le_univ _)
  apply (E_mono hp hb).trans
  rw [E_mul]
  exact (mul_le_mul_of_nonneg_left (var_pop hp h) hc').trans (mul_comm _ _).le

end ManovaMoments
