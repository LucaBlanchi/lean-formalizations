module
public import Proofs.Layers
@[expose] public section
noncomputable section
namespace FiniteResidual

def period (n : ℕ) := (2^(n+1+2)).factorial
instance (n : ℕ) : NeZero (period n) := ⟨Nat.factorial_ne_zero _⟩
theorem period_eq (n : ℕ) : (period n : ℤ) = m (n+1) := rfl
theorem period_sq (n : ℕ) : m n * m n ∣ (period n : ℤ) := square_div n

theorem nonzero (n : ℕ) : (m n : ZMod (period n)) ≠ 0 := by
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  exact (grows (Nat.lt_succ_self n)).not_ge (Int.le_of_dvd (pos n) hh)

theorem no_sign (n : ℕ) : (m n : ZMod (period n)) ≠ -(m n : ZMod (period n)) := by
  intro h
  rw [← Int.cast_neg] at h
  have hh := dvd_neg.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h)
  rw [show -(-m n-m n)=2*m n by ring] at hh
  exact (bigger n).not_ge (Int.le_of_dvd (by linarith [pos n]) hh)

end FiniteResidual
