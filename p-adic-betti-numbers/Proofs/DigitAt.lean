module

public import Proofs.Schedule

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

def residue (x : ℤ_[p]) (k : ℕ) := (PadicInt.toZModPow k x).val

def digitAt (x : ℤ_[p]) (k : ℕ) := residue x (k+1) / p^k

theorem residue_lt (x : ℤ_[p]) (k : ℕ) : residue x k < p^k := ZMod.val_lt _

theorem residue_mod (x : ℤ_[p]) {k n : ℕ} (h : k ≤ n) :
    residue x n % p^k = residue x k := by
  unfold residue
  rw [← ZMod.val_natCast, ← PadicInt.cast_toZModPow k n h, ZMod.cast_eq_val]

theorem quotient_digit (x : ℤ_[p]) {k n : ℕ} (h : k < n) :
    residue x n / p^k % p = digitAt x k := by
  rw [digitAt, ← residue_mod x (show k+1 ≤ n from h), pow_succ, Nat.mod_mul_right_div_self]

theorem digit_lt (x : ℤ_[p]) (k : ℕ) : digitAt x k < p := by
  rw [← quotient_digit x (Nat.lt_succ_self k)]
  exact Nat.mod_lt _ hp.out.pos

theorem residue_pos {x : ℤ_[p]} (hx : residue x 1 = 1) {k : ℕ} (hk : 0 < k) :
    0 < residue x k := by
  have e := residue_mod x hk
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.zero_mod, hx] at e
  contradiction

theorem residue_split (x : ℤ_[p]) {k n : ℕ} (h : k ≤ n) :
    residue x n = residue x n / p^k * p^k + residue x k := by
  rw [← residue_mod x h, mul_comm, Nat.div_add_mod]

def dsum (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dsum p f n + p^n * f n

omit hp in
theorem dsum_lt {f : ℕ → ℕ} (hf : ∀ i, f i < p) (n : ℕ) : dsum p f n < p^n := by
  induction n with
  | zero => simp [dsum]
  | succ n ih =>
    rw [dsum, pow_succ]
    have h := Nat.mul_le_mul_left (p^n) (show f n + 1 ≤ p from hf n)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

theorem prescribed_digits (f : ℕ → ℕ) (hf : ∀ i, f i < p) :
    ∃ x : ℤ_[p], (∀ i, residue x i = dsum p f i) ∧ ∀ i, digitAt x i = f i := by
  have e (i : ℕ) : dsum p f (i+1) ≡ dsum p f i [MOD p^id i] := by
    unfold Nat.ModEq
    rw [dsum, id_eq, Nat.add_mul_mod_self_left]
  obtain ⟨x,hx⟩ := lift_steps (p := p) strictMono_id (dsum p f) e
  simp only [id_eq] at hx
  have h (i : ℕ) : residue x i = dsum p f i := by
    rw [residue, hx, ZMod.val_natCast_of_lt (dsum_lt hf i)]
  refine ⟨x,h,fun i => ?_⟩
  rw [digitAt,h,dsum,Nat.add_mul_div_left _ _ (Nat.pow_pos hp.out.pos),
    Nat.div_eq_of_lt (dsum_lt hf i),zero_add]

theorem marks (m : ℕ → ℕ) :
    ∃ w : ℤ_[p], residue w 1 = 1 ∧ ∀ k, 0 < k → (digitAt w k = 1 ↔ ∃ i, m i = k) := by
  let f (k : ℕ) := if k = 0 ∨ ∃ i, m i = k then 1 else 0
  have hf (k : ℕ) : f k < p := by
    unfold f
    split
    · exact hp.out.one_lt
    · exact hp.out.pos
  obtain ⟨w, hw, h⟩ := prescribed_digits f hf
  refine ⟨w,by rw [hw]; simp [dsum,f],fun k hk => ?_⟩
  rw [h]
  simp [f,hk.ne']

end PadicBetti
