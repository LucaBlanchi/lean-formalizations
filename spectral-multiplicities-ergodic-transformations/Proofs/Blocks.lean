module

public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.FieldTheory.Finite.Basic

/- A nested sequence of periods divisible by m. Pick the fields so that
the ordinary cyclic shift can be multiplied by a scalar of FULL order. -/
@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical

def width (m i : ℕ) := m * i.factorial

variable {m : ℕ} [NeZero m]

instance widthNe (m i : ℕ) [NeZero m] : NeZero (width m i) :=
  ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.factorial_pos i).ne'⟩

lemma width_dvd (m : ℕ) {i j : ℕ} (h : i ≤ j) : width m i ∣ width m j :=
  Nat.mul_dvd_mul_left m (Nat.factorial_dvd_factorial h)

lemma width_succ (m i : ℕ) : width m (i+1) = width m i * (i+1) := by
  simp [width, Nat.factorial_succ, Nat.mul_assoc, Nat.mul_comm]

def nextPrime (n k : ℕ) [NeZero k] :=
  (Nat.exists_prime_gt_modEq_one n (NeZero.ne k)).choose

lemma nextPrime_spec (n k : ℕ) [NeZero k] :
    (nextPrime n k).Prime ∧ n < nextPrime n k ∧ k ∣ nextPrime n k - 1 := by
  obtain ⟨hp, h, h1⟩ := (Nat.exists_prime_gt_modEq_one n (NeZero.ne k)).choose_spec
  exact ⟨hp, h, (Nat.modEq_iff_dvd' hp.one_lt.le).mp h1.symm⟩

def prime (m : ℕ) [NeZero m] : ℕ → ℕ
  | 0 => nextPrime 0 (width m 1)
  | i+1 => nextPrime (prime m i) (width m (i+2))

lemma prime_spec (m i : ℕ) [NeZero m] :
    (prime m i).Prime ∧ width m (i+1) ∣ prime m i - 1 := by
  cases i with
  | zero =>
    have h := nextPrime_spec 0 (width m 1)
    exact ⟨h.1, h.2.2⟩
  | succ i =>
    have h := nextPrime_spec (prime m i) (width m (i+2))
    exact ⟨h.1, h.2.2⟩

lemma prime_strict (m : ℕ) [NeZero m] : StrictMono (prime m) :=
  strictMono_nat_of_lt_succ fun i => (nextPrime_spec (prime m i) (width m (i+2))).2.1

instance primeFact (m i : ℕ) [NeZero m] : Fact (prime m i).Prime :=
  ⟨(prime_spec m i).1⟩

abbrev K (m i : ℕ) [NeZero m] := ZMod (prime m i)
abbrev Block (m i : ℕ) [NeZero m] := ZMod (width m i) → K m i

lemma scalar_exists (m i : ℕ) [NeZero m] :
    ∃ a : (K m i)ˣ, orderOf a = width m (i+1) := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (K m i)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hx
  obtain ⟨k, hk⟩ := (prime_spec m i).2
  rw [hk] at hx
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero] at hk
    have := (prime_spec m i).1.one_lt
    omega
  refine ⟨x^k, ?_⟩
  rw [orderOf_pow_of_dvd hk0 (hx.symm ▸ dvd_mul_left k (width m (i+1))),
      hx, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]

def scalar (m i : ℕ) [NeZero m] := (scalar_exists m i).choose

lemma scalar_pow_eq_one (m i n : ℕ) [NeZero m] :
    (scalar m i : K m i)^n = 1 ↔ width m (i+1) ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_units, scalar, (scalar_exists m i).choose_spec]

def shift (m i : ℕ) [NeZero m] : Block m i ≃+ Block m i where
  toFun x j := scalar m i * x (j - 1)
  invFun x j := ↑(scalar m i)⁻¹ * x (j + 1)
  left_inv x := by funext j; dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul, add_sub_cancel_right]
  right_inv x := by funext j; dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  map_add' x y := by ext j; simp [mul_add]

lemma shift_iter (i n : ℕ) (x : Block m i) (j : ZMod (width m i)) :
    (shift m i)^[n] x j = (scalar m i : K m i)^n * x (j - n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (scalar m i : K m i) * ((shift m i)^[n] x (j - 1)) = _
    rw [ih, pow_succ', mul_assoc, Nat.cast_succ, add_comm (n : ZMod (width m i)), sub_add_eq_sub_sub]

lemma shift_returns (i n : ℕ) (x : Block m i) (h : width m (i+1) ∣ n) :
    (shift m i)^[n] x = x := by
  have h0 := (ZMod.natCast_eq_zero_iff n (width m i)).mpr ((width_dvd m i.le_succ).trans h)
  ext j
  rw [shift_iter, (scalar_pow_eq_one m i n).mpr h, h0, sub_zero, one_mul]

def Line {i : ℕ} (x : Block m i) := ∀ j, j ≠ 0 → x j = 0

lemma shift_line {i : ℕ} (n : ℕ) {x : Block m i} (hx : Line x) (h : x ≠ 0) :
    Line ((shift m i)^[n] x) ↔ width m i ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hn
    by_contra hne
    have h0 := hn n hne
    rw [shift_iter, sub_self] at h0
    have hz := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (scalar m i).ne_zero)
    apply h
    ext j
    by_cases hj : j = 0
    · simpa [hj] using hz
    · exact hx j hj
  · intro hn j hj
    rw [shift_iter, hn, sub_zero, hx j hj, mul_zero]

lemma shift_period {i : ℕ} (n : ℕ) {x : Block m i} (hx : Line x) (h : x ≠ 0) :
    (shift m i)^[n] x = x ↔ width m (i+1) ∣ n := by
  refine ⟨fun he => ?_, shift_returns _ _ _⟩
  have hd := (shift_line n hx h).mp (he.symm ▸ hx)
  have hz : x 0 ≠ 0 := by
    intro h0
    apply h
    ext j
    by_cases hj : j = 0
    · simpa [hj] using h0
    · exact hx j hj
  apply (scalar_pow_eq_one m i n).mp
  have he0 := congrFun he 0
  rw [shift_iter, (ZMod.natCast_eq_zero_iff _ _).mpr hd, sub_zero] at he0
  exact mul_right_cancel₀ hz (he0.trans (one_mul _).symm)

end SpectralMultiplicity
