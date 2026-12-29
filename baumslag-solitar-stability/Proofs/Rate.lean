module
public import Proofs.Budget
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

open Real Filter Topology

theorem exp_bound {Q : ℕ} (h : 2 ≤ Q) (m : ℕ) {b L δ : ℝ} (hd : 0 < δ)
    (hl : L=log (1/δ)) (k : log Q/4 < b) (hs : b*m < L) :
    (Q:ℝ)^(m/4)*δ ≤ exp (-(1-log Q/4/b)*L) := by
  have p : 0 < log Q := log_pos (by exact_mod_cast h)
  have bp : 0 < b := by linarith
  have he : δ = exp (-L) := by rw [hl,one_div,log_inv,neg_neg,exp_log hd]
  conv_lhs =>
    arg 1
    rw [← exp_log (by positivity : 0 < (Q:ℝ)),← exp_nat_mul]
  rw [he,← exp_add,exp_le_exp]
  have aa : 4*((m/4:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 4
  have cc := mul_le_mul_of_nonneg_right aa p.le
  have dd := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ L/b from
    (le_div_iff₀ bp).mpr (by linarith)) p.le
  rw [div_eq_mul_inv L b] at dd
  rw [div_eq_mul_inv _ b]
  linarith

theorem upper_one (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : log q.natAbs/4 < b)
    {δ L : ℝ} (hd : 0 < δ) (hp : 0 < L) (hl : L=log (1/δ))
    (hsmall : L^2*exp (-(1-log q.natAbs/4/b)*L) ≤ b^2) {y : ℝ} (hy : y ∈ WSet q δ) :
    L*y ≤ b := by
  have p := log_pos (show 1 < (q.natAbs:ℝ) by exact_mod_cast hq)
  have bp : 0 < b := by linarith
  obtain ⟨Y,i,s,A,T,w,d,r,_,h,rfl⟩ := hy
  have pos : 0 < (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr r
  by_cases k : b*w.length < L
  · have c := exp_bound hq _ hd hl hb k
    calc
      _ ≤ L*((w.length:ℝ)*q.natAbs^(w.length/4)*dist (T*A) (A^q*T)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).mpr (by
          rw [mul_comm _ (w.length:ℝ)]
          exact null_cost A T hq h)) hp.le
      _ ≤ L * (L/b * exp (-(1-log q.natAbs/4/b)*L)) := by
        rw [mul_assoc (w.length:ℝ)]
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact mul_le_mul ((le_div_iff₀ bp).mpr (by linarith))
          ((mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (q.natAbs:ℝ)^(w.length/4))).trans c)
          (mul_nonneg (by positivity) (nonneg _ _)) (by positivity)
      _ = L^2*exp (-(1-log q.natAbs/4/b)*L) / b := by ring
      _ ≤ b := (div_le_iff₀ bp).mpr (by simpa [sq] using hsmall)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ pos).mpr ((mul_le_of_le_one_right hp.le (bounded _ _)).trans (le_of_not_gt k))

theorem Wupper (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : log q.natAbs/4 < b) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), log (1/δ) * W q δ ≤ b := by
  have p := log_pos (show 1 < (q.natAbs:ℝ) by exact_mod_cast hq)
  have bp : 0 < b := by linarith
  have ea : 0 < 1-log q.natAbs/4/b := sub_pos.mpr ((div_lt_one bp).mpr hb)
  have tt : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  have ll : Tendsto (fun x : ℝ => x^2 * exp (-(1-log q.natAbs/4/b)*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) _ ea
  filter_upwards [self_mem_nhdsWithin, tt.eventually (eventually_gt_atTop 0),
    tt.eventually (ll.eventually (ge_mem_nhds (show 0 < b^2 by positivity)))]
    with δ hd hp hm
  rw [mul_comm,← le_div_iff₀ hp]
  by_cases e : (WSet q δ).Nonempty
  · apply csSup_le e
    intro y hy
    rw [le_div_iff₀ hp,mul_comm]
    exact upper_one q hq b hb hd hp rfl hm hy
  rw [W,Set.not_nonempty_iff_eq_empty.mp e, Real.sSup_empty]
  exact div_nonneg bp.le hp.le

theorem rate (q : ℤ) (hq : 2 ≤ q.natAbs) :
    Tendsto (fun δ : ℝ => log (1/δ) * W q δ) (𝓝[>] 0) (𝓝 (log q.natAbs/4)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,ab,bc⟩ := exists_between ha
    exact (Wlower q hq b bc).mono fun _ e => ab.trans_le e
  intro a ha
  obtain ⟨b,ab,bc⟩ := exists_between ha
  exact (Wupper q hq b ab).mono fun _ e => e.trans_lt bc

end BSStability
