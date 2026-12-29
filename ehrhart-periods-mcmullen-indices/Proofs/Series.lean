module

public import Proofs.Poly
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EhrhartCaps
open Finset PowerSeries

abbrev Series := ℚ⟦X⟧

noncomputable def geom (b : ℕ) : Series := mk fun n => if b ∣ n then 1 else 0
noncomputable abbrev H := geom 1

@[simp] theorem coeff_H (n : ℕ) : coeff n H = 1 := by simp [H,geom]

variable {a b : ℕ}

theorem inv_geom (ha : 0 < a) : (1 - X^a) * geom a = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  by_cases hn : a ≤ n
  · have h : n ≠ 0 := by omega
    simp [hn,h,geom,Nat.dvd_sub_iff_left hn (dvd_refl a)]
  · have h : a ∣ n ↔ n = 0 := ⟨fun h => by_contra fun h0 => hn
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h), by simp +contextual⟩
    simp [geom,h,hn]

theorem grow (ha : 0 < a) (F : Series) (n : ℕ) :
    coeff (n+a) (geom a * F) = coeff n (geom a * F) + coeff (n+a) F := by
  have h := congrArg (coeff (n+a)) (show (1-X^a)*(geom a * F) = F by
    rw [← mul_assoc,inv_geom ha,one_mul])
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem grow_lt (ha : 0 < a) (F : Series) {n : ℕ} (h : n < a) :
    coeff n (geom a * F) = coeff n F := by
  have e := congrArg (coeff n) (show (1-X^a)*(geom a * F) = F by
    rw [← mul_assoc,inv_geom ha,one_mul])
  rwa [sub_mul,one_mul,map_sub,coeff_X_pow_mul',ite_eq_right (by omega),sub_zero] at e

theorem grow_sum (ha : 0 < a) (F : Series) (n : ℕ) :
    coeff n (geom a * F) = ∑ t ∈ range (n / a + 1), coeff (n - a*t) F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < a
    · simp [Nat.div_eq_of_lt h,grow_lt ha F h]
    obtain ⟨m,rfl⟩ : ∃ m, n=m+a := ⟨n-a,by omega⟩
    rw [grow ha,ih m (by omega),Nat.add_div_right _ ha,sum_range_succ' _ (m / a + 1)]
    simp [Nat.mul_succ,Nat.add_sub_add_right]

theorem basic (ha : 0 < a) (n : ℕ) : coeff n (geom a * H) = (n/a:ℕ) + (1:ℚ) := by
  simp [grow_sum ha]

/-- Transverse generating functions. -/
noncomputable def gen (a : ℕ) : Cone → Series
  | .ray => H
  | .A => H * H
  | .B => geom a * H
  | .C => H * H + 2 * (geom a * H - H)
  | .D => 2 * (H * H) - H + 2 * (geom a * H - H)
  | .extend heavy c => geom (weight a heavy) * gen a c

theorem weight_pos (ha : 0 < a) (b : Bool) : 0 < weight a b := by
  cases b <;> simp [weight,ha]

theorem gen_coeff (ha : 0 < a) (c : Cone) (n : ℕ) :
    coeff n (gen a c) = (c.slice a n : ℚ) := by
  have e (n : ℕ) : coeff n (H*H) = n + (1:ℚ) := by simpa [H] using basic (a:=1) (by decide) n
  induction c generalizing n with
  | extend b c ih => simp [gen,Cone.slice,grow_sum (weight_pos ha b),ih]
  | _ => simp only [gen,Cone.slice,two_mul,map_add,map_sub,e,basic ha,coeff_H]; push_cast; ring

/-- At fixed multiples of b, a new weight b merely takes a partial sum. -/
theorem growPoly (hb : 0 < b) (F : Series)
    (h : IsPolynomial fun n => coeff (b*n) F) :
    IsPolynomial fun n => coeff (b*n) (geom b * F) := by
  refine IsPolynomial.of_delta ?_ h.shift
  intro n
  rw [Nat.mul_succ,grow hb]

theorem monoPoly (ha : 0 < a) (u v : ℕ) :
    IsPolynomial fun n => coeff (a^2*n) (H^(u+1)*geom a^v) := by
  have h : IsPolynomial fun n => coeff n (H^(u+1)) := by
    induction u with
    | zero => simp; exact IsPolynomial.const _
    | succ u ih =>
      rw [pow_succ']
      simpa [H] using growPoly (b:=1) (by decide) (H^(u+1)) (by simpa using ih)
  have h' : IsPolynomial fun n => coeff (a*n) (H^(u+1)*geom a^v) := by
    induction v with
    | zero => simpa using h.scale a
    | succ v ih =>
      rw [pow_succ' (geom a), mul_left_comm]
      exact growPoly ha _ ih
  simpa only [sq,mul_assoc] using h'.scale a

end EhrhartCaps
