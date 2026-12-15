module

public import Matrices.QuarticRows
public import Matrices.QuarticInterpolation
public import Matrices.QuarticPicard

@[expose] public section

namespace Matrices.Quartic
open Polynomial Matrix
noncomputable section

theorem curve_det_dvd {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, (p:ℤ) ∣ (z i).1-x₀ ∧ (p:ℤ) ∣ (z i).2-c₀ ∧ R.eval (z i).1 = 27*(z i).2^2) :
    (p:ℤ)^(s*(2*s-1)) ∣ (curveMatrix s z).det := by
  let m := s*(2*s-1)
  obtain ⟨F,hF⟩ := curve_approx p c₀ hp R m
  let H : Fin (s+s) → ℤ[X] :=
    Fin.append (fun j : Fin s => X^j.val) (fun j : Fin s => X^j.val*F)
  let x (i) := (z i).1
  let B := Matrix.of fun i j => (H j).eval (x i)
  have he : ((p^m:ℕ):ℤ) ∣ B.det := by
    rw [Nat.cast_pow]
    have h := residue_det_dvd x p x₀ (fun i => (hz i).1)
    rw [order_sum hs] at h
    exact h.trans (poly_det_dvd x H)
  rw [← Nat.cast_pow]
  refine transfer_det_dvd (B := B) ?_ he
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [curveMatrix,curveRow,B,H,x]
  · simp only [curveMatrix,of_apply,curveRow,B,H,x,Fin.append_right,eval_mul,eval_pow,eval_X,
      ← mul_sub,Nat.cast_pow]
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
      (hF _ _ (hz i).2.1 (hz i).2.2)) _

theorem curve_det_zero {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, (p:ℤ) ∣ (z i).1-x₀ ∧ (p:ℤ) ∣ (z i).2-c₀ ∧ R.eval (z i).1 = 27*(z i).2^2)
    {Y : ℝ} (hY : 0 ≤ Y) (hy : ∀ i, |((z i).1:ℝ)| ≤ Y^2 ∧ |((z i).2:ℝ)| ≤ Y^3)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1))) :
    (curveMatrix s z).det = 0 := by
  by_contra hn
  have hh := Int.le_of_dvd (abs_pos.mpr hn)
    ((dvd_abs _ _).mpr (curve_det_dvd hs hp R z hz))
  have h := (curve_det_bound hs hY z hy).trans_lt hb
  exact h.not_ge (by exact_mod_cast hh)

end
end Matrices.Quartic
