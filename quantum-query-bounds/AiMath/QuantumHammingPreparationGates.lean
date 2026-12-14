module

public import AiMath.QuantumHammingRadialPortValues
public import AiMath.QuantumAEVendor.Papers.arxiv_2608_00741.AmplitudeAmplification

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- A known computational-basis phase gate. The preparation predicates below
inspect only stored matching/coin/ancilla labels, never unknown input bits. -/
noncomputable def knownPredicatePhase {κ : Type*} [Fintype κ] (p : κ→Bool) :
    EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ :=
  projRefl (predProj p) (isOrthogonalProj_predProj p)

 theorem knownPredicatePhase_apply {κ : Type*} [Fintype κ] (p : κ→Bool)
    (v : EuclideanSpace ℂ κ) (i : κ) :
    (knownPredicatePhase p v).ofLp i=if p i then -v.ofLp i else v.ofLp i := by
  rw [knownPredicatePhase,projRefl_apply]
  change v.ofLp i-(2:ℂ)*(predProj p v).ofLp i=_
  rw [predProj_apply]
  cases hp : p i <;>simp [hp] <;>ring

noncomputable def ancillaTarget (a b : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun flag=>if flag then (b:ℂ) else (a:ℂ))

 theorem ancillaTarget_norm (a b : ℝ) (h : a^2+b^2=1) : ‖ancillaTarget a b‖=1 := by
  have hs : ‖ancillaTarget a b‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_bool]
    simpa [ancillaTarget,Complex.norm_real,Real.norm_eq_abs,sq_abs,add_comm] using h
  nlinarith [norm_nonneg (ancillaTarget a b)]

/-- Its only parameters are known real numbers satisfying a^2+b^2=1.
No unknown weighted matching state is supplied to prepareUnitary. -/
noncomputable def ancillaPreparation (a b : ℝ) (h : a^2+b^2=1) :
    EuclideanSpace ℂ Bool≃ₗᵢ[ℂ]EuclideanSpace ℂ Bool :=
  prepareUnitary false (ancillaTarget a b) (ancillaTarget_norm a b h)

 theorem ancillaPreparation_zero (a b : ℝ) (h : a^2+b^2=1) :
    ancillaPreparation a b h (ket false)=ancillaTarget a b :=
  prepareUnitary_ket false (ancillaTarget a b) (ancillaTarget_norm a b h)

abbrev PreparationPort (n : ℕ) :=Bool×MatchingWalkPort n

def isFailurePort {n : ℕ} : MatchingWalkPort n→Bool
  | none=>false
  | some ⟨_,none⟩=>true
  | some ⟨_,some _⟩=>false

def preparationInputPredicate (n : ℕ) (p : PreparationPort n) : Bool :=
  (!p.1)&&isFailurePort p.2

def preparationSuccessPredicate (n : ℕ) (p : PreparationPort n) : Bool :=
  p.1&&(!(isFailurePort p.2))

noncomputable def preparationInputReflection (n : ℕ) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  knownPredicatePhase (preparationInputPredicate n)

noncomputable def preparationSuccessReflection (n : ℕ) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  knownPredicatePhase (preparationSuccessPredicate n)

#print axioms ancillaPreparation_zero
#print axioms knownPredicatePhase_apply
end AiMath.Quantum.Hamming
