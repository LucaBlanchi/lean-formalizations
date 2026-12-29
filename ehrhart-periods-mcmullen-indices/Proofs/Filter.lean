module

public import Proofs.Euler
import Mathlib.Tactic.Linarith

/-! No roots of unity or partial fractions are needed. The congruence h≡n is equivalent
to filling out the depth to a²n by steps of a+1. -/

@[expose] public section
namespace EhrhartCaps
open Finset PowerSeries
noncomputable section

def mon (a i : ℕ) (F : Series) (n : ℕ) : ℚ := (n:ℚ)^i * coeff (a^2*n) (F*geom (a+1))

def W (a i j : ℕ) (F : Series) (n : ℕ) : ℚ :=
  (n:ℚ)^i * ∑ h ∈ range (a^2*n+1), if h % (a+1) = n % (a+1)
    then coeff h F * ((n:ℚ)+2*h+1)^j else 0

variable {a i j r d : ℕ} {F G : Series}

theorem depth (ha : 0 < a) (n : ℕ) : a^2*n = n + (a+1)*((a-1)*n) := by
  obtain _|a := a
  · omega
  rw [Nat.add_sub_cancel]
  ring

theorem W_zero (ha : 0 < a) (i : ℕ) (F : Series) : W a i 0 F = mon a i F := by
  funext n
  unfold W mon
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j (geom (a+1)))]
  congr 1
  apply sum_congr rfl
  intro h hh
  have eq : a+1 ∣ (a^2*n-h) ↔ h % (a+1) = n % (a+1) := by
    rw [← Nat.modEq_iff_dvd' (Nat.le_of_lt_succ (mem_range.mp hh))]
    change h % (a+1) = (a^2*n) % (a+1) ↔ _
    rw [depth ha,Nat.add_mul_mod_self_left]
  simp [geom,eq]

theorem W_next (a i j : ℕ) (F : Series) :
    W a i (j+1) F = W a (i+1) j F + W a i j (F + 2 * E F) := by
  funext n
  simp only [W,Pi.add_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro h _
  simp only [two_mul,map_add,E_coeff]
  split <;> ring

theorem W_count (ha : 0 < a) (c : Cone) (i : ℕ) : W a 0 i (gen a c) = (Cap.mk i c).count a := by
  ext
  simp [W,Cap.count,gen_coeff ha]

theorem mon_add (a i : ℕ) (F G : Series) : mon a i (F+G) = mon a i F + mon a i G := by
  ext
  simp [mon,add_mul,mul_add]

theorem mon_neg (a i : ℕ) (F : Series) : mon a i (-F) = -mon a i F := by
  ext
  simp [mon]

theorem poly_pow (i : ℕ) : IsPolynomial (fun n => (n:ℚ)^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact .const _
  | succ i ih => simp only [pow_succ]; exact ih.mul IsPolynomial.id

theorem mon_adjust (i : ℕ) (ha : 0 < a) {R : Series} (hr : Span a r R)
    (h : F - G = (1-X^(a+1)) * R) : IsPolynomial (mon a i F - mon a i G) := by
  convert (poly_pow i).mul (hr.regular ha) using 1
  funext n
  simp only [Pi.sub_apply,Pi.mul_apply,mon,←mul_sub,←map_sub,←sub_mul,h]
  rw [mul_right_comm,inv_geom (Nat.succ_pos a),one_mul]

theorem mon_H (ha : 0 < a) (i : ℕ) :
    IsPolynomial (mon a i H - (fun n : ℕ => -((n:ℚ)^i * Int.fract ((n:ℚ)/(a+1))))) := by
  convert (poly_pow i).mul (((IsPolynomial.id.mul (IsPolynomial.const
    ((a:ℚ)-1 + 1/(a+1)))).add (IsPolynomial.const 1))) using 1
  funext n
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,mon]
  rw [mul_comm H, basic (Nat.succ_pos a),depth ha, Nat.add_mul_div_left _ _ (Nat.succ_pos a)]
  have he : ⌊(n:ℚ)/(a+1)⌋ = ((n/(a+1):ℕ):ℤ) := by
    rw [←Nat.cast_one (R:=ℚ), ←Nat.cast_add,Int.floor_div_natCast,Int.floor_natCast,
      Int.natCast_ediv,Nat.cast_add,Nat.cast_one]
  rw [Int.fract,he,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  ring

end
end EhrhartCaps
