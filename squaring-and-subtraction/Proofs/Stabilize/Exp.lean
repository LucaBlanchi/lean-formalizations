module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No positive integral power of e is an integer. Integration by parts
on two monomials keeps separate factorial divisors at the endpoints. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open intervalIntegral Real Filter Set
open scoped Nat

def moment (N a b : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..N, (x^a * (N-x)^b) * exp x

lemma parts (N a b : ℕ) :
    moment N a b =
      ((N:ℝ)^a * 0^b * exp N - 0^a * (N:ℝ)^b) -
      ((a:ℝ)*moment N (a-1) b - (b:ℝ)*moment N a (b-1)) := by
  let f (x : ℝ) := x^a * (N-x)^b
  let g (x : ℝ) := a*(x^(a-1) * (N-x)^b) - b*(x^a * (N-x)^(b-1))
  have der (x : ℝ) : HasDerivAt f (g x) x := by
    convert! (hasDerivAt_pow a x).mul (((hasDerivAt_id' x).const_sub (N:ℝ)).pow b) using 1
    unfold g
    simp only [Pi.pow_apply]
    ring
  have cg : Continuous g := by unfold g;fun_prop
  have e := integral_mul_deriv_eq_deriv_mul (a:=(0:ℝ)) (b:=(N:ℝ)) (fun x _ => der x)
    (fun x _ => hasDerivAt_exp x) (cg.intervalIntegrable _ _) (continuous_exp.intervalIntegrable _ _)
  unfold moment
  rw [show (∫ x in (0:ℝ)..N, (x^a*((N:ℝ)-x)^b)*exp x) = _ from e]
  simp only [f,g,sub_self,sub_zero,exp_zero,mul_one,sub_mul,mul_assoc]
  rw [integral_sub,integral_const_mul,integral_const_mul]
  all_goals first | rfl | exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma divisors {N z : ℕ} (h : exp N = z) (a b : ℕ) :
    ∃ u v : ℤ, moment N a b = (a !:ℝ)*u + (b !:ℝ)*v := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => exact ⟨z-1,0,by rw [parts,h];simp⟩
    | succ b ih =>
        obtain ⟨u,v,e⟩ := ih
        refine ⟨-(N:ℤ)^(b+1)+((b:ℤ)+1)*u,v,?_⟩
        rw [parts,Nat.add_sub_cancel,e,Nat.factorial_succ]
        simp only [zero_pow (Nat.succ_ne_zero _),pow_zero,Nat.factorial_zero]
        push_cast;ring
  | succ a ih =>
    induction b with
    | zero =>
        obtain ⟨u,v,e⟩ := ih 0
        refine ⟨-u,(N:ℤ)^(a+1)*z-((a:ℤ)+1)*v,?_⟩
        rw [parts,h,Nat.add_sub_cancel,e,Nat.factorial_succ]
        simp only [zero_pow (Nat.succ_ne_zero _),pow_zero,Nat.factorial_zero]
        push_cast;ring
    | succ b ib =>
        obtain ⟨u,v,e⟩ := ih (b+1)
        obtain ⟨r,s,d⟩ := ib
        refine ⟨-u+((b:ℤ)+1)*r,s-((a:ℤ)+1)*v,?_⟩
        rw [parts,Nat.add_sub_cancel,Nat.add_sub_cancel,e,d,Nat.factorial_succ,Nat.factorial_succ]
        simp only [zero_pow (Nat.succ_ne_zero _)]
        push_cast;ring

lemma exp_ne_nat {N : ℕ} (p : 0 < N) (z : ℕ) : exp N ≠ z := by
  intro eq
  have h : (0:ℝ) < N := by positivity
  have lim : Tendsto (fun n : ℕ => (((N:ℝ)*N)^n / n !) * (exp N * N)) atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((N:ℝ)*N)).mul_const (exp N*N)
  obtain ⟨n,l⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  have pos : 0 < moment N n n := by
    refine integral_pos h (by fun_prop) (fun x hx => ?_) ⟨(N:ℝ)/2,?_,?_⟩
    · exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
        (exp_pos _).le
    · constructor <;> linarith
    have q : 0 < (N:ℝ)-N/2 := by linarith
    positivity
  have upper : moment N n n ≤ ((N:ℝ)*N)^n * exp N * N := by
    rw [← norm_of_nonneg pos.le]
    refine (norm_integral_le_of_norm_le_const (C:=((N:ℝ)*N)^n*exp N) ?_).trans_eq (by simp [abs_of_pos h])
    intro x hx
    rw [uIoc_of_le h.le] at hx
    have s := hx.1
    have t := hx.2
    have r := sub_nonneg.mpr t
    rw [norm_eq_abs,abs_of_nonneg (by positivity),←mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul t (by linarith) r h.le) _)
      (exp_le_exp.mpr t) (exp_pos _).le (by positivity)
  obtain ⟨u,v,e⟩ := divisors eq n n
  rw [←mul_add,←Int.cast_add] at e
  have f : (0:ℝ) < n ! := by positivity
  have one : (1:ℝ) ≤ ↑(u+v) := by
    have q : (0:ℝ) < ↑(u+v) := pos_of_mul_pos_right (e ▸ pos) f.le
    exact_mod_cast (show (1:ℤ) ≤ u+v by exact_mod_cast (show (0:ℤ) < u+v by exact_mod_cast q))
  change ((N:ℝ)*N)^n / n ! * (exp N*N) < 1 at l
  rw [div_mul_eq_mul_div,div_lt_iff₀ f,one_mul] at l
  linarith [mul_le_mul_of_nonneg_left one f.le]

end AMC.Stabilize
