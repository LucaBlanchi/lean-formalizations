module

public import AiMath.QuantumAGZReadoutPhysical

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- Error mass of a fixed computational-basis readout, for one input. -/
noncomputable def readoutWrongMass {n T : ℕ} {W X : Type} [Fintype W] [DecidableEq X]
    (A : ReadoutAlgorithm n 2 W X T) (f : Cube n → X) (x : Cube n) : ℝ :=
  ∑ p, if A.readout p = f x then 0 else Complex.normSq ((A.finalState x).ofLp p)

/-- Classical postprocessing changes no queries and cannot increase the
readout error. The output alphabet need not be finite. -/
theorem readoutWrongMass_map_le {n T : ℕ} {W X Y : Type} [Fintype W]
    [DecidableEq X] [DecidableEq Y] (A : ReadoutAlgorithm n 2 W X T)
    (f : Cube n → X) (g : X → Y) (x : Cube n) :
    readoutWrongMass (A.map g) (g ∘ f) x ≤ readoutWrongMass A f x := by
  classical
  unfold readoutWrongMass
  apply Finset.sum_le_sum
  intro p hp
  have hs : (A.map g).finalState x = A.finalState x := rfl
  rw [hs]
  by_cases he : A.readout p = f x
  · simp [ReadoutAlgorithm.map,Function.comp_def,he]
  · simp only [he,ite_false]
    split_ifs <;> simp [Complex.normSq_nonneg]

theorem readout_instrument_wrong_mass {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (out : κ → Bool) (ψ : Cube n → κ → ℂ) (f : Cube n → Bool) (x : Cube n) :
    (if f x then acceptance (readoutBinaryInstrument out).zero ψ x else
      acceptance (readoutBinaryInstrument out).one ψ x) =
      ∑ p, if out p = f x then 0 else Complex.normSq (ψ x p) := by
  cases hf : f x <;>
    simp only [hf, Bool.false_eq_true, ite_false, ite_true, readoutBinaryInstrument, acceptance]
  all_goals
    apply Finset.sum_congr rfl
    intro p hp
    change Complex.normSq ((Matrix.diagonal _ *ᵥ ψ x) p) = _
    rw [Matrix.mulVec_diagonal]
    cases ho : out p <;> simp [ho]

/-- Extension by zero preserves the complete readout-error sum. This is a
probability identity, not merely preservation of the zero-error case. -/
theorem extend_readout_wrong_mass {ι κ : Type*} [Fintype ι] [Fintype κ]
    (j : ι ↪ κ) (out : ι → Bool) (v : EuclideanSpace ℂ ι) (b : Bool) :
    (∑ p : κ, if Function.extend j out (fun _ => false) p = b then 0 else
      Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p)) =
      ∑ a : ι, if out a = b then 0 else Complex.normSq (v.ofLp a) := by
  classical
  let S : Finset κ := Finset.univ.image j
  let g : κ → ℝ := fun p => if Function.extend j out (fun _ => false) p = b then 0 else
    Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p)
  change (∑ p, g p) = _
  calc
    _ = ∑ p ∈ S, g p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro p hp hnot
      have hpr : p ∉ Set.range j := by
        rintro ⟨a,rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      change (if Function.extend j out (fun _ => false) p = b then 0 else
        Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p)) = 0
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hpr v]
      split_ifs <;> simp only [Complex.normSq_zero]
    _ = ∑ a : ι, g (j a) := Finset.sum_image (fun _ _ _ _ h => j.injective h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have ho : Function.extend j out (fun _ => false) (j a) = out a :=
        j.injective.extend_apply out (fun _ => false) a
      have hv : (AiMath.QuantumAGZCompat.extendByZero j v).ofLp (j a) = v.ofLp a := by
        change Function.extend j v.ofLp 0 (j a) = v.ofLp a
        exact j.injective.extend_apply v.ofLp 0 a
      simp only [g,ho,hv]

/-- Any bounded-error modulus-two readout algorithm is an actual physical
bit-query algorithm at the same budget and with the same error bound. -/
theorem quantumError_le_readoutWrongMass {n T : ℕ} {W : Type} [Fintype W]
    (A : ReadoutAlgorithm n 2 W Bool T) (f : Cube n → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ x, readoutWrongMass A f x ≤ ε) :
    quantumError n T f ≤ ε := by
  classical
  let j := agzWorkspaceEmbedding n W
  let ψ : Cube n → QueryWorkspace n (Fintype.card W+1) → ℂ :=
    fun x => (AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp
  have hψ : PhysicalBitCircuit n (Fintype.card W+1) T ψ :=
    agz_runValue_physical W A.unitary A.init A.norm_init T
  let out : QueryWorkspace n (Fintype.card W+1) → Bool :=
    Function.extend j A.readout (fun _ => false)
  apply csInf_le (quantumFeasibleErrors_bddBelow n T f)
  refine ⟨hε,Fintype.card W+1,T,Nat.succ_pos _,le_rfl,ψ,hψ,readoutBinaryInstrument out,?_⟩
  intro x
  rw [readout_instrument_wrong_mass]
  change (∑ p, if Function.extend j A.readout (fun _ => false) p = f x then 0 else
    Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp p)) ≤ ε
  rw [extend_readout_wrong_mass]
  exact herr x

theorem quantumError_le_postprocessed_readout {n T : ℕ} {W X : Type}
    [Fintype W] [DecidableEq X] (A : ReadoutAlgorithm n 2 W X T)
    (f : Cube n → X) (g : X → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x, readoutWrongMass A f x ≤ ε) :
    quantumError n T (g ∘ f) ≤ ε := by
  apply quantumError_le_readoutWrongMass (A.map g) (g ∘ f) hε
  intro x
  exact (readoutWrongMass_map_le A f g x).trans (herr x)

#print axioms quantumError_le_readoutWrongMass
#print axioms quantumError_le_postprocessed_readout
end AiMath.Quantum
