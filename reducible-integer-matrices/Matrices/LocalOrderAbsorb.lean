module

public import Matrices.LocalOrderUpper

@[expose] public section

namespace Matrices.LocalOrder

def loss (a d C : ℕ) := C * (a+C+1)^(d+1) * (2^d * C^a) + (d+1)

/-- Absorb constants only at primes dividing the order index. -/
theorem absorb {a d p δ C : ℕ} (h : 0 < δ) :
    C * fiberCost p d a δ C ≤ p^(a^2*δ) * (1+δ)^loss a d C := by
  let K := C * (a+C+1)^(d+1) * (2^d * C^a)
  have hc : K ≤ (1+δ)^K :=
    K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hm : a*δ+C+1 ≤ (a+C+1)*(1+δ) := by
    rw [mul_add,mul_one,add_mul,add_mul]
    omega
  calc
    _ ≤ C * (((a+C+1)*(1+δ))^(d+1) * (2^d * (p^(a^2*δ)*C^a))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))
    _ = p^(a^2*δ) * (K * (1+δ)^(d+1)) := by unfold K; rw [mul_pow]; ring
    _ ≤ p^(a^2*δ) * ((1+δ)^K * (1+δ)^(d+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [← pow_add]; rfl

end Matrices.LocalOrder
