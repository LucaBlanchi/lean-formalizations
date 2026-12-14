module

public import AiMath.QuantumQueryRestriction
public import AiMath.QuantumQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Complex-linear action of a real matrix, without assuming amplitudes real. -/
def realMatrixComplexLinear {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) :
    (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun g x := ∑ y, (P x y : ℂ)*g y
  map_add' f g := by ext x; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [Finset.mul_sum,mul_left_comm]

/-- The actual cutoff matrix fixes every complex low-degree amplitude. -/
theorem cutoffMatrix_fixes_complex {n q : ℕ} (g : Cube n → ℂ)
    (hg : g ∈ fourierSpace n q) :
    realMatrixComplexLinear (cutoffMatrix n q) g = g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S,hS,rfl⟩ := hf
    ext x
    have hh := congrFun (cutoffProjection_character n q S (by simpa [cutoff] using hS)) x
    rw [cutoffProjection_kernel] at hh
    change (∑ y, (cutoffKernel n q x y : ℂ)*(walsh S y : ℂ)) = (walsh S x : ℂ)
    exact_mod_cast hh
  | zero => simp
  | add f g hf hg ihf ihg => rw [map_add,ihf,ihg]
  | smul c f hf ih => rw [map_smul,ih]

/-- Real and imaginary parts transfer the principal-matrix restriction bound
without assuming the quantum amplitudes can be chosen real. -/
theorem complex_projection_restriction_energy {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (hPs : P.IsSymm) (hPi : P*P=P)
    (A : Finset Ω) (β : ℝ) (hβ : 0 ≤ β)
    (hprincipal : ∀ v : Ω → ℝ, (∀ x ∉ A, v x=0) →
      v ⬝ᵥ (P *ᵥ v) ≤ β * (v ⬝ᵥ v))
    (g : Ω → ℂ) (hg : realMatrixComplexLinear P g = g) :
    (∑ x ∈ A, Complex.normSq (g x)) ≤ β * ∑ x, Complex.normSq (g x) := by
  have hre : P *ᵥ (fun x => (g x).re) = fun x => (g x).re := by
    ext x
    have hh := congrArg (fun f : Ω → ℂ => (f x).re) hg
    simpa [realMatrixComplexLinear,Matrix.mulVec,dotProduct] using hh
  have him : P *ᵥ (fun x => (g x).im) = fun x => (g x).im := by
    ext x
    have hh := congrArg (fun f : Ω → ℂ => (f x).im) hg
    simpa [realMatrixComplexLinear,Matrix.mulVec,dotProduct] using hh
  have hr := projection_restriction_energy P hPs hPi A β hβ hprincipal _ hre
  have hi := projection_restriction_energy P hPs hPi A β hβ hprincipal _ him
  simpa only [Complex.normSq_apply,Finset.sum_add_distrib,mul_add,pow_two] using add_le_add hr hi

/-- Principal quadratic bound for the real cutoff matrix implies the exact
complex-amplitude restriction hypothesis used by circuit compression. -/
theorem cutoff_complex_restriction {n q : ℕ} (A : Finset (Cube n)) (β : ℝ) (hβ : 0 ≤ β)
    (hprincipal : ∀ v : Cube n → ℝ, (∀ x ∉ A, v x=0) →
      v ⬝ᵥ (cutoffMatrix n q *ᵥ v) ≤ β * (v ⬝ᵥ v))
    (g : Cube n → ℂ) (hg : g ∈ fourierSpace n q) :
    (∑ x ∈ A, Complex.normSq (g x)) ≤ β * ∑ x, Complex.normSq (g x) := by
  exact complex_projection_restriction_energy (cutoffMatrix n q)
    (cutoffKernel_isSymm n q) (cutoffKernel_idempotent n q)
    A β hβ hprincipal g (cutoffMatrix_fixes_complex g hg)

#print axioms cutoff_complex_restriction
end AiMath.Quantum
