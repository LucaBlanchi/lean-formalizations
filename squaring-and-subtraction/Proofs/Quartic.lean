module

public import Proofs.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The negative coefficient of the quartic is visible in a long interval of binary digits. -/
@[expose] public section
namespace AMC

variable {X T M Q t w : ℕ}

theorem tower_big (t : ℕ) : 2 ≤ tower t := Nat.le_self_pow (by positivity) _
theorem tower_mono {u v : ℕ} (h : u ≤ v) : tower u ≤ tower v :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem tower_add (u v : ℕ) : tower (u+v) = tower u ^ (2^v) := by
  unfold tower
  rw [pow_add,pow_mul]

theorem tower_gap (ht : 2 ≤ t) : 4*tower (t-2) < tower t := by
  have h := tower_big (t-2)
  have he : tower t = tower (t-2)^4 := by
    conv_lhs => rw [← Nat.sub_add_cancel ht,tower_add]
    rfl
  rw [he]
  have h3 := Nat.pow_le_pow_left h 3
  rw [show (4:ℕ) = 3+1 by rfl,pow_succ]
  exact (Nat.mul_lt_mul_right (by omega : 0 < tower (t-2))).mpr (by omega)

theorem quartic_eq (hw : w = 1 ∨ w = 2) (h : 2 ≤ T) :
    quartic w T + w*T^2 = T^4 + 2*T^3 + 2*w*T + w^2 := by
  unfold quartic
  have := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 3)
  rcases hw with rfl|rfl <;> exact Nat.sub_add_cancel (by omega)

theorem quartic_large (hw : w = 1 ∨ w = 2) (h : 2 ≤ T) : T^4 < quartic w T := by
  have h2 := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 3)
  have := quartic_eq hw h
  rcases hw with rfl|rfl <;> omega

theorem quartic_bound (hw : w = 1 ∨ w = 2) (h : 4 ≤ T) : quartic w T ≤ T^4 + 3*T^3 := by
  have h2 := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 3)
  have := quartic_eq hw (show 2 ≤ T by omega)
  rcases hw with rfl|rfl <;> nlinarith

theorem quartic_close (hw : w = 1 ∨ w = 2) (h : 4 ≤ T) (hg : 4*Q < T) :
    quartic w T * Q < T^4 * (Q+1) := by
  have he := Nat.mul_le_mul_right Q (quartic_bound hw h)
  have hs := Nat.mul_lt_mul_of_pos_left (show 3*Q < T by omega) (by positivity : 0 < T^3)
  nlinarith

theorem quartic_square (h : 2 ≤ T) :
    quartic 1 T ^ 2 = 1 + 4*T + 2*T^2 + 11*T^4 + 2*T^6 + 4*T^7 + T^8 := by
  have he := quartic_eq (Or.inl rfl) h
  have eq := congrArg (· ^ 2) he
  have hmul := congrArg (fun z => z * T^2) he
  nlinarith

theorem seven_square (h : 2 ≤ T) :
    quartic 2 T ^ 2 = 16 + 32*T + 28*T^4 + 4*T^7 + T^8 := by
  have he := quartic_eq (Or.inr rfl) h
  have eq := congrArg (· ^ 2) he
  have hmul := congrArg (fun z => z * T^2) he
  nlinarith

theorem PowerTwo.dvd {x y : ℕ} (hx : PowerTwo x) (hy : PowerTwo y) (hle : x ≤ y) : x ∣ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)

theorem PowerTwo.pow {x : ℕ} (hx : PowerTwo x) (j : ℕ) : PowerTwo (x^j) := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨i*j,(pow_mul _ _ _).symm⟩

theorem quartic_not_thin (hw : w = 1 ∨ w = 2) (hT : 8 ≤ T) (hp : PowerTwo T) (hX : PowerTwo X)
    (hb : 1 < X) (hs : 4*X ≤ T) (hm : 2*M ≤ X) :
    ¬Thin X (quartic w T) M := by
  intro thin
  have ht : 0 < T := by omega
  have hx : 0 < X := by omega
  let l := Nat.log X (T^3)
  have hle : X^l ≤ T^3 := Nat.pow_log_le_self _ (by positivity)
  have hlt : T^3 < X^l * X := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hb _
  have gap : 4*T^2 < X^l := by
    apply (Nat.mul_lt_mul_right hx).mp
    have := Nat.mul_le_mul_left (T^2) hs
    nlinarith
  obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l by
    by_contra! h
    rw [show l = 0 by omega,pow_zero] at gap
    have := Nat.pow_le_pow_left hT 2
    omega)
  let B := X^l
  have er : 2*(quartic w T % B) ≤ B := by
    unfold B
    rw [he,add_comm]
    have := Nat.mul_le_mul_left 2 (thin.mod_le hx j)
    exact this.trans (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (X^j) hm])
  have hd : B ∣ T^3 := (hX.pow l).dvd (hp.pow 3) hle
  change 4*T^2 < B at gap
  have sm : 2*w*T+w^2 < w*T^2 := by rcases hw with rfl|rfl <;> nlinarith
  have gap' : 2*(w*T^2) < B := by rcases hw with rfl|rfl <;> omega
  have em : (quartic w T + w*T^2) % B = 2*w*T+w^2 := by
    rw [quartic_eq hw (by omega),
      show T^4 + 2*T^3 + 2*w*T + w^2 = (2*w*T+w^2)+T^3*(T+2) by ring,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),add_zero]
    have hl : 2*w*T+w^2 < B := by omega
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hl]
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : w*T^2 < B),
    Nat.mod_eq_of_lt (by omega : quartic w T % B + w*T^2 < B)] at em
  omega

end AMC
