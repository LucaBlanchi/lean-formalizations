module

public import Proofs.Scalars

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem pow_on_line {f : Module.End K V} {x : V} {c : K} (e : f x = c • x) (n : ℕ) :
    (f ^ n) x = c^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, e, ← mul_smul, pow_succ]

variable {T p q : ℕ} {η : K} {h a P L : Module.End K V}

theorem scalar_digit (hp : 1 < p) (hq : 0 < q) (hη : IsPrimitiveRoot η (p*q)) (k j : ℕ) :
    (η^(k+1)/(η-1))^q * ((η-1)⁻¹)^(q*j) = (η/(η-1))^(q*(j+1)) ↔ k ≡ j [MOD p] := by
  have hpq : 1 < p*q := lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ hq)
  have he := sub_ne_zero.mpr (hη.ne_one hpq)
  have hζ : IsPrimitiveRoot (η^q) p := by
    simpa only [Nat.mul_div_cancel p hq] using hη.pow_of_dvd hq.ne' (dvd_mul_left q p)
  calc
    _ ↔ (η^q)^(k+1) * ((η-1)⁻¹)^(q*(j+1)) =
        (η^q)^(j+1) * ((η-1)⁻¹)^(q*(j+1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, mul_assoc, ← pow_add,
        ← pow_mul, mul_comm (k+1), ← pow_mul, ← pow_mul, mul_add, mul_one, add_comm q, mul_add q j, mul_one]
    _ ↔ (η^q)^(k+1) = (η^q)^(j+1) :=
      mul_left_inj' (pow_ne_zero _ (inv_ne_zero he))
    _ ↔ k ≡ j [MOD p] := by
      rw [(hζ.isOfFinOrder (by omega)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
      exact ⟨Nat.ModEq.add_right_cancel' 1,Nat.ModEq.add_right 1⟩

theorem scalar_char (c : ℕ) [CharP K c] (he : η ≠ 1) (hz : η ≠ 0) (k r : ℕ) (hr : r ≤ T) :
    (η^(k+1) * (T-r+(r : K)*η)/(η-1)^2) * (η-1)⁻¹ =
      ((T : K)*η/(η-1)^2) * (η^(k+1)/(η-1)) ↔ c ∣ T-r := by
  have h : η-1 ≠ 0 := sub_ne_zero.mpr he
  rw [← CharP.cast_eq_zero_iff K c, Nat.cast_sub hr, ← sub_eq_zero]
  have e : (η^(k+1) * (T-r+(r : K)*η)/(η-1)^2) * (η-1)⁻¹ -
      ((T : K)*η/(η-1)^2) * (η^(k+1)/(η-1)) =
        (-η^(k+1)/(η-1)^2) * (T-r : K) := by
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hz))
    (pow_ne_zero _ h))]

theorem on_character (c : ℕ) [CharP K c] (hp : 1 < p) (hq : 0 < q)
    (hη : IsPrimitiveRoot η (p*q)) (d : Relations T η h a P) (hL : (a-1)*L=1)
    {x : V} (hx : P x = x) (hn : x ≠ 0) (k j : ℕ) {r : ℕ} (hr : 0 < r) (hr' : r < T) :
    (((S a P L (k*T+r))^q) ((S a P L 0 ^ (q*j)) x) =
        (S a P L 1 ^ (q*(j+1))) x ↔ k ≡ j [MOD p]) ∧
    (R a P L (k*T+r) (S a P L 0 x) = R a P L 0 (S a P L (k*T+r) x) ↔ c ∣ T-r) := by
  have hpq : 1 < p*q := lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ hq)
  have he := hη.ne_one hpq
  have e₀ := S_zero d he hL (by omega) hx
  have e₁ := S_pos d he hL hx (show 0 < 1 by decide) (by omega)
  have e := S_formula d he hL hx k hr hr'.le
  constructor
  · rw [pow_on_line e₀, map_smul, pow_on_line e, pow_on_line e₁, ← mul_smul, mul_comm]
    exact (smul_left_injective K hn).eq_iff.trans (scalar_digit hp hq hη k j)
  · rw [e₀,e,map_smul,map_smul,R_formula d he hL hx k hr'.le,R_zero d he hL hx,
      ← mul_smul, ← mul_smul, mul_comm ((η-1)⁻¹), mul_comm (η^(k+1)/(η-1))]
    exact (smul_left_injective K hn).eq_iff.trans
      (scalar_char c he (hη.ne_zero (by omega)) k r hr'.le)

end PadicBetti
