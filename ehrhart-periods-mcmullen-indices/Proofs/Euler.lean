module

public import Proofs.Span
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace EhrhartCaps
open PowerSeries

noncomputable def E (F : Series) := X * derivative F

theorem E_coeff (F : Series) (h : ℕ) : coeff h (E F) = (h:ℚ)*coeff h F := by
  unfold E
  conv_lhs => rw [← pow_one (X : Series),coeff_X_pow_mul']
  cases h with
  | zero => simp
  | succ h => simp [coeff_derivative,mul_comm]

theorem E_add (F G : Series) : E (F+G) = E F + E G := by simp [E,mul_add]
theorem E_neg (F : Series) : E (-F) = -E F := by simp [E]
theorem E_mul (F G : Series) : E (F*G) = E F * G + F * E G := by
  simp only [E,Derivation.leibniz,smul_eq_mul]; ring

variable {a b u v r : ℕ} {F : Series}

theorem E_geom (hb : 0 < b) : E (geom b) = b * (geom b*geom b - geom b) := by
  have d : E (1-X^b) = -((b:Series) * X^b) := by
    obtain _|b := b
    · omega
    rw [E,map_sub,derivative_one,derivative_pow,derivative_X,Nat.add_sub_cancel,pow_succ]
    ring
  have h := E_mul (1-X^b) (geom b)
  rw [inv_geom hb,show E 1 = 0 by simp [E],d] at h
  have h' := congrArg (· * geom b) h
  calc
    _ = (1-X^b)*geom b * E (geom b) := by rw [inv_geom hb,one_mul]
    _ = (b:Series) * X^b * geom b * geom b := by linear_combination -h'
    _ = _ := by linear_combination - (b:Series)*geom b * inv_geom hb

theorem E_pow (hb : 0 < b) (u : ℕ) : E (geom b^u) =
    (u:Series)*b*(geom b*(geom b^u) - geom b^u) := by
  induction u with
  | zero => simp [E]
  | succ u ih =>
    rw [pow_succ,E_mul,ih,E_geom hb,Nat.cast_succ]; ring

namespace Span

theorem natMul (h : Span a r F) (u : ℕ) : Span a r ((u:Series)*F) := by
  induction u with
  | zero => simpa using h.sub h
  | succ u ih => simpa [add_mul] using ih.add h

theorem diff (ha : 0 < a) (h : Span a r F) : Span a (r+1) (E F) := by
  induction h with
  | mono u v ht =>
    have h := Span.mono (a:=a) u v ht
    have h0 := h.mono_rank (Nat.le_succ _)
    have h1 := (h.light.sub h0).natMul (u+1)
    have h2 := ((h.heavy.sub h0).natMul a).natMul v
    convert h1.add h2 using 1
    rw [E_mul,E_pow (by decide : 0 < 1),E_pow ha]
    unfold H; ring
  | add _ _ h1 h2 => rw [E_add]; exact h1.add h2
  | neg _ h1 => rw [E_neg]; exact h1.neg

end Span

end EhrhartCaps
