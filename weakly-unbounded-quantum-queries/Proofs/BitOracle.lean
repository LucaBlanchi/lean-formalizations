module

public import Proofs.ComplexTensor
import Mathlib.Tactic.Linarith

/-! The answer Hadamard diagonalizes the bit oracle. Binary projective measurement
probabilities are determined by the signed expectation. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
variable {A W : Type} [Fintype W]

def bitOracle (x : Cube A) (u : Bool × A → ℂ) (i : Bool × A) : ℂ :=
  if x i.2 = 0 then u i else u (!i.1,i.2)

def outcome {W : Type} [Fintype W] (M : UnitaryGate W) (u : W → ℂ) (b : Bit) :=
  fun i => (u i + (sign b : ℂ) * M.act u i) / (1 + 1)

def answerHadamard : Gate Bool where
  act :=
    { toFun := fun u b => (u false + (if b then -u true else u true)) / Real.sqrt 2
      map_add' := by
        intro u v
        funext b
        cases b <;> simp <;> ring
      map_smul' := by
        intro c u
        funext b
        cases b <;> simp <;> ring }
  preserve u v := by
    simp only [inner,Fintype.sum_bool,LinearMap.coe_mk,AddHom.coe_mk,ite_true,
      Bool.false_eq_true,ite_false,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

theorem answer_twice (v : Bool → ℝ) :
    answerHadamard.act (answerHadamard.act v) = v := by
  funext b
  cases b <;> simp [answerHadamard,← add_div,← sub_eq_add_neg,← sub_div,div_div,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def answerBasis (A : Type) [Fintype A] : UnitaryGate (Bool × A) :=
  (answerHadamard.columns A).complexify

theorem basis_involution [Fintype A] (u : Bool × A → ℂ) :
    (answerBasis A).act ((answerBasis A).act u) = u := by
  refine Gate.complex_involution _ ?_ _
  intro v
  funext i
  exact congrFun (answer_twice (fun b => v (b,i.2))) i.1

theorem basis_action [Fintype A] (x : Cube A) (u : Bool × A → ℂ) :
    (answerBasis A).act (bitOracle x u) =
      fun i => (address x (fixedAddress i) : ℂ) * (answerBasis A).act u i := by
  funext ⟨b,i⟩
  apply Complex.ext
  all_goals
    cases b <;> by_cases h : x i = 0 <;>
      simp [answerBasis,Gate.complexify,Gate.columns,answerHadamard,
        bitOracle,fixedAddress,address,sign,h] <;> ring

theorem outcome_probability (M : UnitaryGate W) (u : W → ℂ) (hu : overlap u u = 1) (b : Bit) :
    overlap (outcome M u b) (outcome M u b) =
      (1 + sign b * overlap u (M.act u)) / 2 := by
  have h : overlap (M.act u) (M.act u) = 1 := (M.preserve u u).trans hu
  have eq : overlap (outcome M u b) (outcome M u b) =
      (overlap u u + overlap (M.act u) (M.act u) + 2 * sign b * overlap u (M.act u)) / 4 := by
    unfold overlap
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rcases bit_cases b with rfl|rfl <;> simp [outcome,one_add_one_eq_two,div_eq_mul_inv] <;> ring
  rw [eq,h,hu]
  ring

theorem outcome_eigen (M : UnitaryGate W) (hm : ∀ u, M.act (M.act u) = u)
    (u : W → ℂ) (b : Bit) : M.act (outcome M u b) = (sign b : ℂ) • outcome M u b := by
  have e : outcome M u b = (2 : ℂ)⁻¹ • (u + (sign b : ℂ) • M.act u) := by
    funext i
    simp [outcome,one_add_one_eq_two,div_eq_inv_mul]
  rw [e,map_smul,map_add,map_smul,hm]
  rcases bit_cases b with rfl|rfl <;> simp [add_comm]

theorem outcome_sum (M : UnitaryGate W) (u : W → ℂ) :
    outcome M u 0 + outcome M u 1 = u := by
  funext i
  simp [outcome]
  ring

end WeakQueries
