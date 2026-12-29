module

public import Proofs.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Accounting for workspace and bias of the pure register construction. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {d n : ℕ}

def padded (d : ℕ) := 16*d^3*2^d

theorem sufficient (hd : 2 ≤ d) :
    bits d ≤ padded d ∧
    2*2^d + (d+1)*(2*(2*d^2*2^d)+1) ≤ padded d := by
  let z := 2^d
  have hp : 1 ≤ z := one_le_pow₀ (by decide)
  have he : 1 ≤ d^2 := one_le_pow₀ (by omega)
  have h : 1 ≤ d^2*z := one_le_mul_of_one_le_of_one_le he hp
  have h' : z ≤ d^2*z := Nat.le_mul_of_pos_left _ he
  have e : d^2*z*2 ≤ d^2*z*d := Nat.mul_le_mul_left _ hd
  have a : d+1 ≤ 2*d := by omega
  have b : 2*(2*d^2*z)+1 ≤ 5*(d^2*z) := by linarith
  change 4*d^2*z ≤ 16*d^3*z ∧ 2*z+(d+1)*(2*(2*d^2*z)+1) ≤ 16*d^3*z
  constructor
  · linarith
  linarith [Nat.mul_le_mul a b]

theorem pure_example (hd : 2 ≤ d) (e : Tables (d^2) × Cube (Fin d) ↪ A)
    (hn : padded d ≤ Fintype.card A) :
    feasible (pureRegister A) ((dots (Fin d)).freeFn e) (2*d^2+(4*d+1))
      (probability (Blocks (d^2)) (Cube (Fin d)) * (1/Real.sqrt (Fintype.card (Cube (Fin d))))) := by
  have : NeZero d := ⟨by omega⟩
  let L := dots (Fin d)
  let a := probability (Blocks (d^2)) (Cube (Fin d))
  let v := Form.required e
  have hi : Function.Injective (Function.uncurry v) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hh : ((false,i),x) = ((false,j),y) := e.injective h
    simpa using hh
  obtain ⟨z,hz,hy,hn'⟩ := linearity v hi
  obtain ⟨p,hp,he⟩ := L.sparse_free e
  obtain ⟨h₁,h₂⟩ := probability_range (I:=Blocks (d^2)) (V:=Cube (Fin d))
  have small : a ≤ 1 := h₂.trans (by norm_num)
  have hrun := hp.combine hz h₁.le small
  have hw : 2*Fintype.card (Cube (Fin d)) + (Fintype.card (Fin d)+1)*
      (2*Fintype.card (Blocks (d^2) × Cube (Fin d))+1) ≤ Fintype.card A := by
    simpa [Blocks] using (sufficient hd).2.trans hn
  rw [Fintype.card_fin] at hrun hw
  have lt : 0 < 1 / Real.sqrt (Fintype.card (Cube (Fin d))) := by positivity
  have le : 1 / Real.sqrt (Fintype.card (Cube (Fin d))) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num) (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos))).trans (by norm_num)
  have hle := mul_le_of_le_one_right h₁.le le
  refine ⟨mul_pos h₁ lt,hle.trans small,_,hrun.register hw,?_⟩
  intro x
  by_cases u : L.valid v x
  · rw [hy x u]
    obtain ⟨l,hl⟩ := u
    rw [L.freeAnswer e l x hl,he _ _ hl,mul_zero,add_zero,← mul_assoc,mul_comm (sign _),mul_assoc,
      ← mul_assoc (sign _),sign_mul,one_mul]
  have hh := mul_le_mul_of_nonneg_left (hn' _ u) (sub_nonneg.mpr small)
  have hx := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (adaptive_bound hp.relax x)) h₁.le
  rw [Form.freeFn,dite_eq_right u,sign_one,neg_one_mul]
  unfold a at hh
  have aux (a b p z : ℝ) (ha : 0 < a) (hs : a ≤ 1/4) (hle : b ≤ a)
      (hz : (1-a)*z ≤ (1-a)* -(4*a)) (hx : a*p ≤ a*1) : b ≤ -(a*p+(1-a)*z) := by
    nlinarith only [hle,hz,hx,mul_le_mul_of_nonneg_left hs ha.le,ha]
  exact aux _ _ _ _ h₁ h₂ hle hh hx

theorem register_upper (hd : 2 ≤ d) (e : Tables (d^2) × Cube (Fin d) ↪ A)
    (hn : padded d ≤ Fintype.card A) :
    admits (pureRegister A) ((dots (Fin d)).freeFn e) ∧
    cost (pureRegister A) ((dots (Fin d)).freeFn e) ≤ 2*(d:ℝ)^2+14*d := by
  have : NeZero d := ⟨by omega⟩
  have h := pure_example hd e hn
  refine ⟨⟨_,_,h⟩,h.upper.trans ?_⟩
  have hp := probability_range (I:=Blocks (d^2)) (V:=Cube (Fin d))
  unfold budget
  rw [show ∀ x y : ℝ, 1/(x*(1/y)) = 1/x*y from fun x y => by
    rw [← div_eq_mul_one_div,div_div_eq_mul_div];ring]
  rw [logb_mul (one_div_ne_zero hp.1.ne') (by positivity),log_root (by positivity),
    vector_card,Nat.cast_pow,Nat.cast_ofNat,log_two_pow]
  push_cast
  linarith [overhead_block hd,show (2:ℝ) ≤ d by exact_mod_cast hd]

end WeakQueries
