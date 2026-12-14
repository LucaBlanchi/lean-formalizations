module

public import AiMath.QuantumSOSGram
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace AiMath.Quantum
open Matrix Filter Topology
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A PSD matrix entry is bounded by the arithmetic mean of the corresponding
diagonal entries. This supplies compactness without a matrix norm choice. -/
theorem psd_entry_abs_le_diagonal_mean (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (i j : ι) : |K i j| ≤ (K i i+K j j)/2 := by
  have hsym : K j i=K i j := by simpa using hK.isHermitian.apply i j
  have hquad (t : ℝ) : 0 ≤ K i i+t*K i j+t*K j i+t^2*K j j := by
    have h := hK.dotProduct_mulVec_nonneg (Pi.single i 1+t • Pi.single j 1)
    simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_smul,
      add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      Matrix.mulVec_single_one,single_dotProduct,one_mul,
      Matrix.col_apply,smul_eq_mul] at h
    nlinarith only [h]
  rw [abs_le]
  have hplus := hquad 1
  have hminus := hquad (-1)
  rw [hsym] at hplus hminus
  constructor <;> nlinarith

/-- A trace-controlled slice of supported PSD Gram matrices. -/
def supportedGramSlice (P : Matrix ι ι ℝ) (M : ℝ) : Set (Matrix ι ι ℝ) :=
  {K | K.PosSemidef ∧ P*K*P=K ∧ ∀ i, K i i ≤ M}

/-- The diagonal bounds control every entry, hence make the closed slice compact. -/
theorem supportedGramSlice_isCompact (P : Matrix ι ι ℝ) (M : ℝ) :
    IsCompact (supportedGramSlice P M) := by
  have hclosed : IsClosed (supportedGramSlice P M) := by
    have hs : IsClosed {K : Matrix ι ι ℝ | P*K*P=K} :=
      isClosed_eq (by fun_prop) continuous_id
    have hd : IsClosed {K : Matrix ι ι ℝ | ∀ i, K i i ≤ M} := by
      simp_rw [Set.setOf_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_le (show Continuous (fun K : Matrix ι ι ℝ => K i i) by fun_prop)
        (continuous_const : Continuous (fun _ : Matrix ι ι ℝ => M))
    exact Matrix.posSemidef_is_closed.inter (hs.inter hd)
  let box : Set (Matrix ι ι ℝ) :=
    Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : ι => Set.Icc (-M) M))
  have hc : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply hc.of_isClosed_subset hclosed
  intro K hK
  change ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, -M ≤ K i j ∧ K i j ≤ M
  intro i _ j _
  have he := psd_entry_abs_le_diagonal_mean K hK.1 i j
  have hi := hK.2.2 i
  have hj := hK.2.2 j
  apply abs_le.mp
  linarith

#print axioms psd_entry_abs_le_diagonal_mean
#print axioms supportedGramSlice_isCompact
end AiMath.Quantum
