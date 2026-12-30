module
public import Proofs.Necessity.Periodic

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {D h i j : ℕ} {f : Seq}
def term (f : Seq) (i : ℕ) : Seq := fun n => f n * (n:ℚ)^i

theorem powers (p : Per D f) (hD : 0 < D) (i k : ℕ) (n : ℤ) :
    diff D k (term f i) n = f n * D^i *
      (fwdDiff (1 : ℚ))^[k] (fun t => t^i) (n / (D:ℚ) - k) := by
  induction k generalizing n with
  | zero =>
    simp only [init,iterate_zero_apply,term,Nat.cast_zero,sub_zero]
    rw [mul_assoc, ← mul_pow,mul_div_cancel₀ _ (by positivity)]
  | succ k ih =>
    rw [step,ih,ih,p.down,iterate_succ_apply']
    push_cast
    rw [fwdDiff,show (n:ℚ)/D - (k+1:ℚ) + 1 = n/D - k by ring,
      show ((n:ℚ)-D)/D - k = n/D - (k+1:ℚ) by field_simp; ring,mul_sub]

theorem vanish (p : Per D f) (hD : 0 < D) (e : i < j) : diff D j (term f i) = 0 := by
  ext n
  rw [powers p hD, fwdDiff_iter_pow_eq_zero_of_lt e]
  simp

theorem leading (p : Per D f) (hD : 0 < D) (i : ℕ) :
    diff D i (term f i) = fun n => f n * ((D:ℚ)^i * i.factorial) := by
  ext n
  rw [powers p hD,fwdDiff_iter_eq_factorial]
  simp [mul_assoc]

theorem extract (p : Per D f) (hD : 0 < D) {k : ℕ}
    (e : Ends (diff h k (diff D i (term f i)))) : Per h f := by
  rw [leading p hD] at e
  let c := (D:ℚ)^i * i.factorial
  have hp : Per D (fun n => f n * c) := fun n => congrArg (· * c) (p n)
  have u := hp.of_diff (h := h) (i := k) hD ((hp.it h k).kill hD e)
  intro n
  exact mul_right_cancel₀ (show c ≠ 0 by unfold c; positivity) (u n)

theorem top_diff (hd : h ∣ D) (hh : 0 < h) (p : Per h f) (d : ℕ) :
    Ends (diff D d (diff h 2 (term f (d+1)))) := by
  apply Ends.divisor hd
  rw [diff,diff,← iterate_add_apply,← diff,vanish p hh (by omega : d+1 < d+2)]
  exact Eventually.of_forall (fun _ => rfl)

end EhrhartCaps.Nec
