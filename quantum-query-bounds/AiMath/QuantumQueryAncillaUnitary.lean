module

public import AiMath.QuantumQueryPhysicalPhase
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Kronecker
open Matrix

/-- Apply an ancillary unitary while leaving the query and answer registers
unchanged. This is a genuine unitary on the canonical physical workspace. -/
noncomputable def ancillaMatrix {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (QueryWorkspace n m) (QueryWorkspace n m) ℂ :=
  U ⊗ₖ (1 : Matrix (Option (Fin n) × Bool) (Option (Fin n) × Bool) ℂ)

 theorem ancillaMatrix_unitary {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ*U=1) :
    (ancillaMatrix (n := n) U)ᴴ * ancillaMatrix (n := n) U = 1 := by
  simp only [ancillaMatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  rw [← Matrix.mul_kronecker_mul,hU]
  simp

 theorem mix_ancillaMatrix {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (v : Cube n → Fin m → ℂ) :
    mixState (ancillaMatrix (n := n) U) (fun x => phaseLift (n := n) (v x)) =
      fun x => phaseLift (n := n) (U *ᵥ v x) := by
  funext x j
  obtain ⟨a,index,b⟩ := j
  change (∑ k : QueryWorkspace n m,
    (U a k.1*(if (index,b)=k.2 then (1:ℂ) else 0))*phaseLift (v x) k) =
      phaseLift (n := n) (U *ᵥ v x) (a,index,b)
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [phaseLift,Matrix.mulVec,dotProduct]
  by_cases hi : index=none
  · simp only [hi,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · simp [hi]

 theorem PhysicalBitCircuit.ancilla_mix {n m q : ℕ}
    (v : Cube n → Fin m → ℂ)
    (h : PhysicalBitCircuit n m q (fun x => phaseLift (n := n) (v x)))
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ*U=1) :
    PhysicalBitCircuit n m q (fun x => phaseLift (n := n) (U *ᵥ v x)) := by
  have hh := PhysicalBitCircuit.mix (ancillaMatrix U) (ancillaMatrix_unitary U hU) h
  rwa [mix_ancillaMatrix] at hh

#print axioms PhysicalBitCircuit.ancilla_mix
end AiMath.Quantum
