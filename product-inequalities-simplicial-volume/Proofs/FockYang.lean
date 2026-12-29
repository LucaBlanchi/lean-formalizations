module

public import Proofs.FockLoss

@[expose] public section

namespace ProductVolume.Fock

open Finset
noncomputable section

variable {V : Type*} [Fintype V] {n : ℕ}

theorem cauchy (F G : Form V n) : dot F G ^ 2 ≤ dot F F * dot G G := by
  unfold dot
  rw [div_pow,div_mul_div_comm,sq (Singular.mass n)]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ F G

variable [DecidableEq V] {A : Two V}

theorem dual_estimate {u : ℝ} (hu : 0 ≤ u) {F : Form V (n+2)} (h : alternating F) (a : horizontal F)
    (ih : ∀ G : Form V n, alternating G → horizontal G → dot (L A G) (L A G) ≤ u * dot G G) :
    dot (C A F) (C A F) ≤ u * dot F F := by
  have B := ih (C A F) (h.C _) (a.C h _)
  have D := (cauchy (L A (C A F)) F).trans (mul_le_mul_of_nonneg_right B (positive F))
  rw [dual (h.C _) h,sq,mul_comm u,mul_assoc] at D
  by_cases p : 0 < dot (C A F) (C A F)
  · exact le_of_mul_le_mul_left D p
  exact (le_of_not_gt p).trans (mul_nonneg hu (positive _))

omit [DecidableEq V] in
theorem energy_nonneg (A : Two V) : 0 ≤ energy A :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)

def rate (k r : ℕ) := ((r:ℝ)+1)*(k-r : ℝ)/k

theorem recurrence (k r : ℕ) (hk : r+2 ≤ k) :
    rate k (r+1) = 1 + (1 - 2/((k:ℝ)-r)) * rate k r := by
  unfold rate
  have h : (r:ℝ)+2 ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hq : 0 < (k:ℝ)-r := by linarith
  rw [Nat.cast_succ];field_simp;ring

theorem yang [Nonempty V] (hA : skew A) (b : centered A) (k : ℕ)
    (hk : Fintype.card V = 2*k+1) (r : ℕ) (hr : r < k)
    (F : Form V (2*r)) (h : alternating F) (a : horizontal F) :
    dot (L A F) (L A F) ≤ rate k r * energy A * dot F F := by
  induction r with
  | zero =>
    have hp : (k : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [norm_vacuum h hA];simp [rate,hp]
  | succ r ih =>
    have ha : (r:ℝ)+2 ≤ k := by exact_mod_cast hr
    have H : 0 < (k:ℝ)-r := by linarith
    have step := dual_estimate (show 0 ≤ rate k r * energy A from
      mul_nonneg (div_nonneg (by positivity) (by positivity)) (energy_nonneg _)) h a
      (ih (by omega))
    have U := loss_bound hA b h a (((k:ℝ)-r)⁻¹)
    have E' : (((k:ℝ)-r)⁻¹)^2 * ((Fintype.card V:ℝ)-1-↑(2*r)) = 2/((k:ℝ)-r) := by
      rw [hk];push_cast;field_simp;ring
    erw [E'] at U
    have h' : 0 ≤ 1 - 2/((k:ℝ)-r) := by rw [sub_nonneg,div_le_iff₀ H];linarith
    erw [norm_L h hA,recurrence k r hr]
    simp only [div_eq_mul_inv] at *
    linarith only [mul_le_mul_of_nonneg_left step h',U]

end
end ProductVolume.Fock
