module

public import Proofs.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A shifted quartic has nonnegative coefficients but its constant term forces a large cost. -/
@[expose] public section
namespace AMC
open Filter Set Topology

theorem eventual_lower (C u B N : ℕ) {f : ℕ → ℕ}
    (hB : 2 ≤ B) (hBs : B ≤ tower u)
    (hlo : ∀ t, tower t ^ 4 ≤ f t)
    (hclose : ∀ᶠ t : ℕ in atTop, f t * tower (t-2) < tower t^4 * (tower (t-2)+1))
    (hmod : ∀ t X, PowerTwo X → B < X → X ≤ tower t → f t % X = B)
    (hbig : C + u + required C (3*N) (C+2) < length B)
    (hN : 8 < (N:ℝ)*(4/2^C)) :
    ∀ᶠ t : ℕ in atTop, t+C < length (f t) := by
  by_contra hno
  have hf : ∃ᶠ t : ℕ in atTop, length (f t) ≤ t+C := by
    intro ev
    exact hno (ev.mono fun _ h => lt_of_not_ge h)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hclose
  have bounds : ∀ᶠ t : ℕ in atTop, tower t^4 ≤ f t ∧ f t ≤ 2*tower t^4 := by
    filter_upwards [hclose] with t ht
    have := tower_big (t-2)
    refine ⟨hlo t,Nat.le_of_mul_le_mul_right ?_ (show 0 < tower (t-2) by omega)⟩
    exact ht.le.trans (by nlinarith [Nat.mul_le_mul_left (tower t^4) this])
  obtain ⟨t,K,a,b,_,hl,hk,h,ha,hs,hb,he⟩ := frequent_shadow C N (u+L) hN hf bounds
  exact hbig.not_ge (from_shadow h hs hb (by rw [ha,hb]; exact hL t (by omega)) he hk
    (by omega) hB hBs (by rw [ha]; exact hmod t))

theorem shifted_formula {Y : ℕ} (hy : 2 ≤ Y) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ ∀ X : ℕ, quartic 1 (X+Y) =
    X^4 + X*((4*Y+2)*X^2+b*X+c) + quartic 1 Y := by
  let b := 6*Y^2 + 6*Y - 1
  let c := 4*Y^3 + 6*Y^2 + 2 - 2*Y
  have ly := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) Y
  have eb : b + 1 = 6*Y^2 + 6*Y := Nat.sub_add_cancel (by omega)
  have ec : c + 2*Y = 4*Y^3 + 6*Y^2 + 2 := Nat.sub_add_cancel (by omega)
  refine ⟨b,c,by omega,by omega,fun X => ?_⟩
  have hb := congrArg (· * X^2) eb
  have hc := congrArg (· * X) ec
  linarith only [hb,hc,quartic_eq (Or.inl rfl) hy,
    quartic_eq (Or.inl rfl) (show 2 ≤ X + Y by omega)]

theorem shifted_estimate {Y : ℕ} (hy : 2 ≤ Y) :
    ∀ᶠ t : ℕ in atTop, quartic 1 (tower t + Y) * tower (t-2) <
      tower t^4 * (tower (t-2)+1) := by
  obtain ⟨b,c,_,_,hp⟩ := shifted_formula hy
  let M := (4*Y+2)+b+c+quartic 1 Y
  filter_upwards [eventually_ge_atTop (M+3)] with t ht
  have h : 0 < tower t := by have := tower_big t; omega
  have upper : quartic 1 (tower t + Y) ≤ tower t^4 + M*tower t^3 := by
    rw [hp]
    unfold M
    have hq : 1 ≤ tower t^3 := Nat.one_le_of_lt (by positivity)
    linarith only [Nat.mul_le_mul_left b (Nat.pow_le_pow_right h (by decide : 2 ≤ 3)),
      Nat.mul_le_mul_left c (Nat.pow_le_pow_right h (by decide : 1 ≤ 3)),
      Nat.mul_le_mul_left (quartic 1 Y) hq]
  have hlt : M < tower (t-2) :=
    lt_of_lt_of_le (by omega : M < t-2) (tower_strict.id_le _)
  have square_eq : tower t = tower (t-2)^4 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ t),tower_add]
    rfl
  have mg : M*tower (t-2) < tower t := by
    rw [square_eq]
    have h2 := tower_big (t-2)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < tower (t-2)))
      (by rw [← sq (tower (t-2))]; exact Nat.pow_le_pow_right (by omega) (by decide))
  linarith only [Nat.mul_le_mul_right (tower (t-2)) upper,
    Nat.mul_lt_mul_of_pos_right mg (by positivity : 0 < tower t^3)]

theorem shifted_diverges (C : ℕ) :
    ∃ s : ℕ, ∀ᶠ t : ℕ in atTop, t+C < length (quartic 1 (tower t + tower s)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8 / (4 / (2:ℝ)^C))
  have ub := (div_lt_iff₀ (by positivity : 0 < 4 / (2:ℝ)^C)).mp hN
  obtain ⟨s,hs,hs'⟩ := ((quartic_diverges (Or.inl rfl)
    (C+3+required C (3*N) (C+2))).and (eventually_ge_atTop 2)).exists
  have h := tower_big s
  have h' : 4 ≤ tower s := by have := tower_gap hs'; have := tower_big (s-2); omega
  have b := quartic_large (Or.inl rfl) h
  have bs : quartic 1 (tower s) ≤ tower (s+3) := by
    rw [tower_add]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < tower s) (by decide : 5 ≤ 2^3))
    nlinarith [quartic_bound (Or.inl rfl) h',
      Nat.mul_le_mul_right (tower s^3) h',Nat.mul_le_mul_right (tower s^4) h']
  refine ⟨s,eventual_lower C (s+3) (quartic 1 (tower s)) N
    (by have := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) (tower s); omega) bs
    ?_ (shifted_estimate h) ?_ (by omega) ub⟩
  · intro t
    exact (Nat.pow_le_pow_left (Nat.le_add_right _ _) 4).trans
      (quartic_large (Or.inl rfl) (show 2 ≤ tower t + tower s by omega)).le
  · intro t X hx hb he
    obtain ⟨b,c,_,_,hp⟩ := shifted_formula h
    have hd := hx.dvd (show PowerTwo (tower t) from ⟨_,rfl⟩) he
    rw [hp,Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_add (dvd_pow hd (by decide : (4:ℕ) ≠ 0)) (dvd_mul_of_dvd_left hd _)),zero_add,
      Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb]

end AMC
