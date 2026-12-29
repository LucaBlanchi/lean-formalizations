module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Choose.Dvd

/- Exact torsion units of the mapping tori. Retain the first two
nonconstant terms in the binomial expansion, over ℕ throughout. -/
@[expose] public noncomputable section

namespace NonNormalTower

lemma binomial (m z : ℕ) :
    ∃ r : ℕ, (1+z)^m = 1 + m*z + m.choose 2*z^2 + z^3*r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨m.choose 2+(1+z)*r, ?_⟩
    rw [pow_succ, hr, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    ring

variable {p : ℕ} [hp : Fact p.Prime]

def depth (p : ℕ) := if p = 2 then 4 else 2

def seed (p : ℕ) (b : Bool) :=
  if p = 2 then (if b then 3 else 5) else 1 + p

def degree (p : ℕ) (b : Bool) := 1 + p^depth p * seed p b

def unitPart (p : ℕ) (b : Bool) (k : ℕ) := (degree p b ^ (p^k) - 1) / p^(depth p+k)

def loss (p : ℕ) := if p = 2 then 1 else 0

lemma lift_one (n u : ℕ) (h : loss p < n) :
    ∃ v, (1+p^n*u)^p = 1+p^(n+1)*v ∧ v ≡ u [MOD p^(n - loss p)] := by
  by_cases he : p = 2
  · subst p
    have hn : 1 < n := h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn.le
    subst n
    refine ⟨u+2^k*u^2, ?_, ?_⟩
    · simp only [pow_add]
      ring
    · simp only [loss, ite_true, Nat.add_sub_cancel_left]
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _))
  · have hh := hp.out.two_le
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (k := 2) (by decide) (by omega)
    have hn : 0 < n := by simpa [loss,he] using h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    subst n
    obtain ⟨r, hr⟩ := binomial p (p^(1+k)*u)
    refine ⟨u+p^(1+k)*(c*u^2+p^k*u^3*r), ?_, ?_⟩
    · rw [hr, hc]
      simp only [pow_add]
      ring
    · simp only [loss, he, ite_false, Nat.sub_zero]
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _))

lemma identity_of_equality {b : Bool} {k u : ℕ}
    (h : degree p b ^ (p^k) = 1+p^(depth p+k)*u) : unitPart p b k = u := by
  rw [unitPart, h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

lemma exact_power (p : ℕ) [Fact p.Prime] (b : Bool) (k : ℕ) :
    degree p b ^ (p^k) = 1 + p^(depth p+k) * unitPart p b k := by
  induction k with
  | zero =>
    have h : degree p b ^ (p^0) = 1 + p^(depth p+0) * seed p b := by simp [degree]
    rw [identity_of_equality h]
    exact h
  | succ k ih =>
    have hd : loss p < depth p + k := by unfold depth loss; split <;> omega
    obtain ⟨v,hv,_⟩ := lift_one _ (unitPart p b k) hd
    have h : degree p b ^ (p^(k+1)) = 1 + p^(depth p+(k+1)) * v := by
      rw [pow_succ p k, pow_mul, ih, hv, Nat.add_assoc]
    rw [identity_of_equality h]
    exact h

lemma unitPart_zero (p : ℕ) [Fact p.Prime] (b : Bool) :
    unitPart p b 0 = seed p b := identity_of_equality (by simp [degree])

lemma unit_step (p : ℕ) [Fact p.Prime] (b : Bool) (k : ℕ) :
    unitPart p b (k+1) ≡ unitPart p b k [MOD p^(depth p+k-loss p)] := by
  have hd : loss p < depth p + k := by unfold depth loss; split <;> omega
  obtain ⟨v,hv,he⟩ := lift_one (p := p) (depth p+k) (unitPart p b k) hd
  have h : degree p b ^ (p^(k+1)) = 1 + p^(depth p+(k+1)) * v := by
    rw [pow_succ p k, pow_mul, exact_power, hv, Nat.add_assoc]
  rw [identity_of_equality h]; exact he

lemma unit_compat (p : ℕ) [Fact p.Prime] (b : Bool) {i j : ℕ} (h : i ≤ j) :
    unitPart p b j ≡ unitPart p b i [MOD p^(depth p+i-loss p)] := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ k hk ih =>
    exact ((unit_step p b k).of_dvd (pow_dvd_pow _ (by omega))).trans ih

lemma unit_residue (p : ℕ) [Fact p.Prime] (b : Bool) (k : ℕ) :
    unitPart p b k ≡ seed p b [MOD p^(depth p-loss p)] := by
  simpa only [unitPart_zero, Nat.add_zero] using unit_compat p b (Nat.zero_le k)

end NonNormalTower
