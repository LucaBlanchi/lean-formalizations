module

public import AiMath.QuantumQueryPhysicalMeasurement
public import AiMath.QuantumQueryInterrogation
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def answerScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

 theorem answerScale_normSq : Complex.normSq answerScale = (1/2:ℝ) := by
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [answerScale,Complex.normSq_ofReal]
  field_simp
  nlinarith

/-- Embed arbitrary ancillary amplitudes with inactive index and the normalized
minus state in the answer register. -/
noncomputable def phaseLift {n m : ℕ} (v : Fin m → ℂ) : QueryWorkspace n m → ℂ :=
  fun j => if j.2.1=none then answerScale*(bitSign j.2.2 : ℂ)*v j.1 else 0

 theorem phaseLift_normSq {n m : ℕ} (v : Fin m → ℂ) :
    (∑ j : QueryWorkspace n m,Complex.normSq (phaseLift v j)) =
      ∑ a,Complex.normSq (v a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  simp [phaseLift,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    Complex.normSq_mul,answerScale_normSq,bitSign]
  <;> ring

/-- Compute the requested index into a clean query register by an
input-independent controlled permutation; applying it again uncomputes it. -/
def routeIndex {n m : ℕ} (schedule : Fin m → Option (Fin n)) :
    Equiv.Perm (QueryWorkspace n m) :=
  Function.Involutive.toPerm
    (fun j => (j.1,Equiv.swap none (schedule j.1) j.2.1,j.2.2)) (by
      intro j
      obtain ⟨a,index,b⟩ := j
      simp)

noncomputable def routeMatrix {n m : ℕ} (schedule : Fin m → Option (Fin n)) :
    Matrix (QueryWorkspace n m) (QueryWorkspace n m) ℂ :=
  (routeIndex schedule).permMatrix ℂ

 theorem routeMatrix_unitary {n m : ℕ} (schedule : Fin m → Option (Fin n)) :
    (routeMatrix schedule)ᴴ * routeMatrix schedule = 1 := by
  simp only [routeMatrix,Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
  simp

theorem mix_routeMatrix {n m : ℕ} (schedule : Fin m → Option (Fin n))
    (ψ : Cube n → QueryWorkspace n m → ℂ) (x : Cube n) (j : QueryWorkspace n m) :
    mixState (routeMatrix schedule) ψ x j = ψ x (routeIndex schedule j) := by
  change ((routeIndex schedule).permMatrix ℂ *ᵥ ψ x) j = _
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- One standard bit query, with index computation and uncomputation, gives
exactly the desired coordinate phase on the ancillary amplitudes. -/
theorem phaseKickback_identity {n m : ℕ} (schedule : Fin m → Option (Fin n))
    (v : Cube n → Fin m → ℂ) :
    mixState (routeMatrix schedule)
      (bitQueryState canonicalIndex canonicalFlip
        (mixState (routeMatrix schedule) (fun x => phaseLift (v x)))) =
      fun x => phaseLift (fun a => (optionPhase (schedule a) x : ℂ)*v x a) := by
  funext x j
  simp only [mix_routeMatrix]
  obtain ⟨a,index,b⟩ := j
  cases hs : schedule a with
  | none =>
    cases index <;> cases b <;>
      simp [mix_routeMatrix,routeIndex,Function.Involutive.toPerm,bitQueryState,canonicalIndex,canonicalFlip,
        phaseLift,optionPhase,hs,bitSign]
  | some i =>
    cases index with
    | none =>
      cases b <;> cases hx : x i <;>
        simp [mix_routeMatrix,routeIndex,Function.Involutive.toPerm,bitQueryState,canonicalIndex,canonicalFlip,
          phaseLift,optionPhase,hs,bitSign,hx] <;> ring
    | some k =>
      by_cases hk : k=i
      · subst k
        cases b <;> cases hx : x i <;>
          simp [mix_routeMatrix,routeIndex,Function.Involutive.toPerm,bitQueryState,canonicalIndex,canonicalFlip,
            phaseLift,optionPhase,hs,bitSign,hx]
      · cases b <;> cases hx : x k <;>
          simp [mix_routeMatrix,routeIndex,Function.Involutive.toPerm,bitQueryState,canonicalIndex,canonicalFlip,
            phaseLift,optionPhase,hs,bitSign,hx,hk,Equiv.swap_apply_def]

end AiMath.Quantum
