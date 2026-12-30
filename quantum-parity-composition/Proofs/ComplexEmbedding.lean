module

public import Proofs.ComplexModels
import Mathlib.Tactic.Linarith

/-! A real compression of the underlying real space lifts to a complex
compression by pairing the two inputs z and −iz. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Coordinate Complex
open scoped Classical
variable {W A H : Type} [Fintype W] [Fintype H] {t : ℕ}

theorem CCircuit.linear {U : CCircuitFn A W} (h : CCircuit A W t U) (x : Cube A)
    (u v : W → ℂ) (c : ℂ) : U x (u + c • v) = U x u + c • U x v := by
  induction h with
  | start => rfl
  | free _ G ih => simp only [ih,map_add,map_smul]
  | query _ p ih =>
    simp only [ih]
    funext j
    simp [mul_add,mul_left_comm]

theorem realPart_I (u v : W → ℂ) : realPart (-Complex.I • u) (-Complex.I • v) = realPart u v := by
  refine sum_congr rfl fun j _ => ?_
  simp [add_comm]

namespace Pair

def mix (u v : Vec H) := extendState u + Complex.I • extendState v

omit [Fintype H] in
theorem mix_apply (u v : Vec H) (j : H) : mix u v j = ⟨u j,v j⟩ := by
  apply Complex.ext <;>simp [mix,extendState]

theorem product (u v a b : Vec H) :
    realPart (mix u v) (mix a b) = inner u a + inner v b := by
  simp [realPart,mix_apply,inner,sum_add_distrib]

def left (v : W → ℂ) := (Real.sqrt 2)⁻¹ • splitState v
def right (v : W → ℂ) := left (-Complex.I • v)

omit [Fintype W] in
theorem left_add (u v : W → ℂ) : left (u+v) = left u + left v := by
  funext ⟨i,j⟩
  cases i <;>simp [left,splitState,mul_add]

omit [Fintype W] in
theorem left_scale (v : W → ℂ) (c : ℂ) :
    left (c • v) = c.re • left v - c.im • right v := by
  funext ⟨i,j⟩
  cases i <;>simp [left,right,splitState] <;>ring

omit [Fintype W] in
theorem right_scale (v : W → ℂ) (c : ℂ) :
    right (c • v) = c.re • right v + c.im • left v := by
  funext ⟨i,j⟩
  cases i <;>simp [left,right,splitState] <;>ring

def lift (J : Vec (Bool × W) →ₗ[ℝ] Vec H) : (W → ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun := fun v => mix (J (left v)) (J (right v))
  map_add' u v := by
    funext j
    apply Complex.ext <;>simp [right,smul_add,left_add,mix_apply]
  map_smul' c v := by
    funext j
    apply Complex.ext <;>simp [left_scale,right_scale,mix_apply]

theorem left_inner (u v : W → ℂ) : inner (left u) (left v) = realPart u v/2 := by
  rw [left,left,scale_left,scale_right,splitState_inner,← mul_assoc,← mul_inv,← sq,
    Real.sq_sqrt (by norm_num)]
  ring

theorem right_inner (u v : W → ℂ) : inner (right u) (right v) = realPart u v/2 := by
  rw [right,right,left_inner,realPart_I]

theorem isometry {J : Vec (Bool × W) →ₗ[ℝ] Vec H}
    (hJ : ∀ u v,inner (J u) (J v) = inner u v) (u v : W → ℂ) :
    herm (lift J u) (lift J v) = herm u v := by
  have e (u v : W → ℂ) : realPart (lift J u) (lift J v) = realPart u v := by
    change realPart (mix _ _) (mix _ _) = _
    rw [product,hJ,hJ,left_inner,right_inner]
    ring
  rw [herm,herm,e,← map_smul,e]

end Pair
end ParityComposition
