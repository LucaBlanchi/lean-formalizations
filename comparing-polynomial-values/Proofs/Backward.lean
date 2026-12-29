module

public import Proofs.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inverse problem on integral arguments of an arbitrary rational function. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {P A B : ℚ[X]} {r b : ℕ}

lemma rat_degree (F : ℤ[X]) : (ratPoly F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective _

lemma backward_linear (d : 0 < P.natDegree) (l : 0 < P.leadingCoeff)
    (hr : P.eval (r:ℚ) = b) (bwd : Backward P) : P.natDegree = 1 := by
  obtain ⟨D,h,F,eq⟩ := common_denom P
  obtain ⟨H,g,deg,_,comp⟩ := progression d l hr h eq
  have lg := line_growth (r:=r) h
  have le : Cheaper (line D r) H := by
    obtain ⟨K,hK⟩ := bwd
    refine ⟨K,?_⟩
    have grow : Tendsto (fun n : ℕ => D*n+r) atTop atTop :=
      tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_right _ _)) tendsto_id
    filter_upwards [grow.eventually hK,grow_input g.1 g.2 0] with n hn pos
    have hh := congrArg (fun Q : ℚ[X] => Q.eval (n:ℚ)) comp
    simp only [eval_comp,rat_eval,line,eval_add,eval_mul,eval_C,eval_X] at hh
    have he : P.eval ((D*n+r:ℕ):ℚ) = (H.eval (n:ℤ)).toNat := by
      rw [←Int.cast_natCast (H.eval (n:ℤ)).toNat,Int.toNat_of_nonneg (by omega)]
      simpa using hh
    rw [line,eval_add,eval_mul,eval_C,eval_X,eval_C,←Nat.cast_mul,←Nat.cast_add,Int.toNat_natCast]
    exact hn _ (by omega) he
  obtain ⟨U,hu⟩ := (compare_polys lg g).1 le
  have e := congrArg Polynomial.natDegree hu
  rw [rat_degree,line_degree h,natDegree_comp,rat_degree,deg] at e
  exact (Nat.eq_one_of_mul_eq_one_left e.symm)

lemma backward_necessity (d : 0 < P.natDegree) (l : 0 < P.leadingCoeff)
    (hr : P.eval (r:ℚ) = b) (bwd : Backward P) :
    ∃ a c : ℕ, 0 < a ∧ C (a:ℚ)*P = X-C (c:ℚ) := by
  have dd := backward_linear d l hr bwd
  have pn : P ≠ 0 := by intro h;rw [h,natDegree_zero] at d;omega
  have form := eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree pn,dd];rfl : P.degree = 1)
  let a := P.leadingCoeff
  let c := P.coeff 0
  let Q := C a⁻¹*(X-C c)
  have ap : 0 < a := l
  have pe : P = C a*X+C c := form
  have deg : Q.natDegree = 1 := by
    rw [show Q = C a⁻¹*(X-C c) from rfl,natDegree_C_mul (by positivity),natDegree_X_sub_C]
  have lead : 0 < Q.leadingCoeff := by
    rw [show Q = C a⁻¹*(X-C c) from rfl,leadingCoeff_mul,leadingCoeff_C,
      (monic_X_sub_C c).leadingCoeff,mul_one];positivity
  have inverse (x y : ℚ) : P.eval x = y ↔ Q.eval y = x := by
    rw [pe,show Q = C a⁻¹*(X-C c) from rfl,eval_mul,eval_C,eval_sub,eval_X,eval_C,eval_add,
      eval_mul,eval_C,eval_X,eval_C,inv_mul_eq_div,div_eq_iff ap.ne']
    constructor <;> intro e <;> linarith
  have fwd : Forward Q := by
    obtain ⟨K,hK⟩ := bwd
    obtain ⟨N,hN⟩ := eventually_atTop.mp hK
    refine ⟨K,?_⟩
    filter_upwards [rat_grow lead (by omega) N,eventually_gt_atTop 0] with m hm mp n hn eq
    rw [eq] at hm
    exact hN n (by exact_mod_cast hm.le) m mp ((inverse _ _).mpr eq)
  obtain ⟨U,pos,eu⟩ := forward_necessity (by omega) lead ((inverse _ _).mp hr) fwd
  have ud : U.natDegree = 1 := by rw [←rat_degree,←eu,deg]
  have ne : U ≠ 0 := by intro h;rw [h,natDegree_zero] at ud;omega
  have pos' : 0 < U.leadingCoeff := lt_of_le_of_ne (pos _) (leadingCoeff_ne_zero.mpr ne).symm
  have eu' : Q = C (U.leadingCoeff:ℚ)*X+C (U.coeff 0:ℚ) := by
    rw [eu]
    conv_lhs =>
      arg 1
      rw [eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree ne,ud];rfl : U.degree = 1)]
    simp [ratPoly]
  have e : Q.comp P = X := by
    rw [show Q = C a⁻¹*(X-C c) from rfl,C_mul_comp,sub_comp,X_comp,C_comp,pe,
      add_sub_cancel_right,←mul_assoc,← map_mul,inv_mul_cancel₀ ap.ne',map_one,one_mul]
  rw [eu',add_comp,C_mul_comp,X_comp,C_comp] at e
  refine ⟨U.leadingCoeff.toNat,(U.coeff 0).toNat,by omega,?_⟩
  rw [←Int.cast_natCast U.leadingCoeff.toNat,Int.toNat_of_nonneg pos'.le,
    ←Int.cast_natCast (U.coeff 0).toNat,Int.toNat_of_nonneg (pos 0)]
  exact eq_sub_of_add_eq e

end PolyPowers
