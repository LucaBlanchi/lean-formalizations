module

public import Matrices.QuarticRoots

@[expose] public section

namespace Matrices
open Polynomial
noncomputable section

def quarticC (A : IntSquare 4) := (quarticCenter A).charpoly.coeff 1

theorem quartic_expand_aux {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4) (h₃ : f.coeff 3 = 0) :
    f = X^4+C (f.coeff 2)*X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
  have hh := f.as_sum_range_C_mul_X_pow' (n := 5) (by omega)
  have hc : f.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  norm_num [Finset.sum_range_succ,hc,h₃] at hh
  exact hh.trans (by norm_num;ring)

theorem quartic_expand (A : IntSquare 4) :
    (quarticCenter A).charpoly =
      X^4+C (quarticB A)*X^2+C (quarticC A)*X+C (quarticD A) := by
  apply quartic_expand_aux (quarticCenter A).charpoly_monic (by simp)
  have hu := (quarticCenter A).trace_eq_neg_charpoly_coeff
  rw [quarticCenter_trace,Fintype.card_fin] at hu
  exact neg_eq_zero.mp hu.symm

theorem quarticC_zero {A : IntSquare 4} (h : quarticC A = 0) : CenteredEven A := by
  unfold CenteredEven
  rw [quartic_expand,h]
  simp [add_comp,mul_comp,pow_comp]
  ring

theorem quartic_eval (A : IntSquare 4) (x : ℚ) :
    256 * (A.map (Int.castRingHom ℚ)).charpoly.eval x =
      (4*x-A.trace)^4 + (quarticB A : ℚ)*(4*x-A.trace)^2 +
      (quarticC A : ℚ)*(4*x-A.trace) + (quarticD A : ℚ) := by
  rw [← quartic_eval_center,Matrix.charpoly_map,quartic_expand]
  simp

theorem quartic_same_poly {A B : IntSquare 4} (ht : A.trace = B.trace)
    (h₂ : quarticB A = quarticB B) (h₁ : quarticC A = quarticC B)
    (h₀ : quarticD A = quarticD B) : A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  apply Polynomial.funext
  intro x
  have hh := quartic_eval A x
  rw [ht,h₂,h₁,h₀] at hh
  exact mul_left_cancel₀ (by norm_num : (256:ℚ) ≠ 0) (hh.trans (quartic_eval B x).symm)

variable {K : Type*} [Field K]

theorem quartic_aeval [CharZero K] (A : IntSquare 4) {x : K}
    (hx : aeval x (A.charpoly.map (Int.castRingHom ℚ)) = 0) :
    (4*x-(A.trace:K))^4 + (quarticB A:K)*(4*x-A.trace)^2 +
    (quarticC A:K)*(4*x-A.trace) + (quarticD A:K) = 0 := by
  let l : ℚ[X] := C 4 * X - C (A.trace : ℚ)
  have hp : C 256 * A.charpoly.map (Int.castRingHom ℚ) =
      l^4 + C (quarticB A:ℚ)*l^2 + C (quarticC A:ℚ)*l + C (quarticD A:ℚ) := by
    apply Polynomial.funext
    intro y
    rw [← Matrix.charpoly_map]
    simpa only [l,eval_mul,eval_C,eval_add,eval_pow,eval_sub,eval_X] using quartic_eval A y
  have hh := congrArg (aeval x) hp
  simp only [l,map_mul,map_add,map_pow,map_sub,aeval_X,map_ofNat,map_intCast,hx,mul_zero] at hh
  exact hh.symm

namespace Quartic
variable {x y z w b c d : K}

def root (b c d x : K) := x^4+b*x^2+c*x+d = 0

theorem pair (hx : root b c d x) (hy : root b c d y) (hne : x ≠ y) :
    x^3+x^2*y+x*y^2+y^3+b*(x+y)+c = 0 := by
  unfold root at hx hy
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx-hy

theorem triple (hx : root b c d x) (hy : root b c d y) (hz : root b c d z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x^2+y^2+z^2+x*y+x*z+y*z+b = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linear_combination pair hx hy hxy - pair hx hz hxz

theorem vieta {a : Fin 4 → K} (hi : Function.Injective a)
    (hr : ∀ i, root b c d (a i)) :
    let x := a 0
    let y := a 1
    let z := a 2
    let w := a 3
    w = -x-y-z ∧ b = -(x^2+y^2+z^2+x*y+x*z+y*z) ∧ c = (x+y)*(x+z)*(y+z) ∧ d = x*y*z*w := by
  have h₁ := triple (hr 0) (hr 1) (hr 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h₂ := triple (hr 0) (hr 1) (hr 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hw : a 3 = -a 0-a 1-a 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (by decide : (3:Fin 4) ≠ 2)))
    linear_combination h₂-h₁
  refine ⟨hw,?_,?_,?_⟩
  · linear_combination h₁
  · linear_combination pair (hr 0) (hr 1) (hi.ne (by decide)) - (a 0 + a 1)*h₁
  · have hh := hr 0
    unfold root at hh
    rw [hw]
    linear_combination hh - a 0 * pair (hr 0) (hr 1) (hi.ne (by decide)) + (a 0*a 1)*h₁

end Quartic
end
end Matrices
