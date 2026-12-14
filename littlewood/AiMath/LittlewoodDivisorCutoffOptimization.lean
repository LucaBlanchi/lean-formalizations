module

public import AiMath.LittlewoodQuantitativeDivisorBound
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace AiMath.Littlewood
open Polynomial Filter
open scoped Classical Topology

/-- Optimize the integer cutoff without replacing floor(n^(1/3)) by an
unproved real-valued approximation. -/
theorem quantitative_divisor_cutoff {N : ℕ} (hN : 2≤N) {c : ℝ} (hc : 0<c)
    (hl : 1≤Real.log (N:ℝ)) :
    ∃ L : ℕ,
      (((2*L^2+2:ℕ):ℝ)*Real.log (N+1:ℝ)+Real.log 2*
        ((N:ℝ)/(L+1:ℝ)+(Real.log 2+Real.log (N+1:ℝ))/(c/Real.log (N:ℝ)^3)))≤
      max (8+Real.log 2) (3*Real.log 2/c)*
        ((N:ℝ)^((2:ℝ)/3)*Real.log (N:ℝ)+Real.log (N:ℝ)^4) := by
  let u := (N:ℝ)^((1:ℝ)/3)
  let L := Nat.floor u
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hu0 : 0≤u := Real.rpow_nonneg hn0.le _
  have hu1 : 1≤u := Real.one_le_rpow (by linarith) (by norm_num)
  have hu2 : 1≤u^2 := one_le_pow₀ hu1
  have hcube : u^3=(N:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]
    norm_num
  have hpower : u^2=(N:ℝ)^((2:ℝ)/3) := by
    dsimp [u]
    rw [← Real.rpow_natCast,← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hL : (L:ℝ)≤u := Nat.floor_le hu0
  have hLu : u≤(L:ℝ)+1 := (Nat.lt_floor_add_one u).le
  have hL2 : (L:ℝ)^2≤u^2 := pow_le_pow_left₀ (by positivity) hL 2
  have hL0 : (0:ℝ)<(L:ℝ)+1 := by positivity
  have hNdiv : (N:ℝ)/((L:ℝ)+1)≤u^2 := by
    apply (div_le_iff₀ hL0).mpr
    rw [← hcube]
    calc
      u^3=u^2*u := by ring
      _≤u^2*((L:ℝ)+1) := mul_le_mul_of_nonneg_left hLu (sq_nonneg _)
  have hlog0 : 0≤Real.log (N:ℝ) := by linarith
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2≤Real.log (N:ℝ) := Real.log_le_log (by norm_num) hn2
  have hs : Real.log (N+1:ℝ)≤2*Real.log (N:ℝ) := by
    calc
      _≤Real.log (2*(N:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _=Real.log 2+Real.log (N:ℝ) := Real.log_mul (by norm_num) hn0.ne'
      _≤_ := by linarith
  have hs0 : 0≤Real.log (N+1:ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) N; linarith)
  have hpool : (((2*L^2+2:ℕ):ℝ)*Real.log (N+1:ℝ))≤8*(u^2*Real.log (N:ℝ)) := by
    push_cast
    calc
      (2*(L:ℝ)^2+2)*Real.log (N+1:ℝ)≤(4*u^2)*(2*Real.log (N:ℝ)) :=
        mul_le_mul (by nlinarith) hs hs0 (by positivity)
      _=_ := by ring
  have hdegree : Real.log 2*((N:ℝ)/(L+1:ℝ))≤Real.log 2*(u^2*Real.log (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hlog2
    exact hNdiv.trans (le_mul_of_one_le_right (sq_nonneg u) hl)
  have hmahler : Real.log 2*((Real.log 2+Real.log (N+1:ℝ))/(c/Real.log (N:ℝ)^3))≤
      (3*Real.log 2/c)*Real.log (N:ℝ)^4 := by
    rw [div_div_eq_mul_div]
    calc
      _≤Real.log 2*((3*Real.log (N:ℝ))*Real.log (N:ℝ)^3/c) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hc.le) hlog2
      _=_ := by ring
  refine ⟨L,?_⟩
  have hcost : (((2*L^2+2:ℕ):ℝ)*Real.log (N+1:ℝ)+Real.log 2*
      ((N:ℝ)/(L+1:ℝ)+(Real.log 2+Real.log (N+1:ℝ))/(c/Real.log (N:ℝ)^3)))≤
      (8+Real.log 2)*(u^2*Real.log (N:ℝ))+(3*Real.log 2/c)*Real.log (N:ℝ)^4 := by
    calc
      _=(((2*L^2+2:ℕ):ℝ)*Real.log (N+1:ℝ)+Real.log 2*((N:ℝ)/(L+1:ℝ)))+
        Real.log 2*((Real.log 2+Real.log (N+1:ℝ))/(c/Real.log (N:ℝ)^3)) := by ring
      _≤(8*(u^2*Real.log (N:ℝ))+Real.log 2*(u^2*Real.log (N:ℝ)))+
        (3*Real.log 2/c)*Real.log (N:ℝ)^4 := add_le_add (add_le_add hpool hdegree) hmahler
      _=_ := by ring
  apply hcost.trans
  rw [← hpower]
  calc
    _≤max (8+Real.log 2) (3*Real.log 2/c)*(u^2*Real.log (N:ℝ))+
        max (8+Real.log 2) (3*Real.log 2/c)*Real.log (N:ℝ)^4 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) hlog0))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _=_ := by ring

#print axioms quantitative_divisor_cutoff
end AiMath.Littlewood
