module

public import AiMath.QuantumQueryBatchCanonicalization

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

 theorem batchOutputMass_nonneg (phase : Bool) {n q m : ℕ}
    (W : Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ)
    (v : BatchWorkspace n q m → ℂ) (x : Cube n) :
    0≤batchOutputMass phase W v x :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

 theorem batchOutputMass_bit_sum_one (n q m : ℕ)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) (x : Cube n) :
    batchOutputMass false G.zero v x+batchOutputMass false G.one v x=1 := by
  exact (G.mass_conservation (batchBitOracle n q m x *ᵥ v)).trans
    ((unitary_normSq_sum _ (batchBitOracle_unitary n q m x) v).trans hv)

/-- The uniform-input error of every literal simultaneous-bit-query algorithm
is exactly the error of some real canonical state and binary measurement. -/
theorem bit_batch_canonical_average (n q m : ℕ) (f : Cube n → Bool)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (u : RetainedFourier n q → ℝ)
      (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ),
      (∀ S,0≤u S) ∧ (∑ S,(u S)^2)=1 ∧ E.PosSemidef ∧ (1-E).PosSemidef ∧
      (2:ℝ)^(-(n:ℤ))*(∑ x,batchWrongProbability false f G v x) =
        canonicalAverageError (fun x => bitSign (f x)) q E u := by
  obtain ⟨u,E,hu,hunit,hE,hEc,hp⟩ := bit_batch_canonical_measurement n q m v hv G
  refine ⟨u,E,hu,hunit,hE,hEc,?_⟩
  rw [canonicalAverageError_boolean]
  simp only [_root_.zpow_neg,zpow_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  cases hf : f x with
  | true => simpa [batchWrongProbability,hf] using hp x
  | false =>
    simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false]
    have hm := batchOutputMass_bit_sum_one n q m v hv G x
    rw [hp x] at hm
    linarith

 theorem parallelFeasibleErrors_bddBelow (phase : Bool) (n q : ℕ) (f : Cube n → Bool) :
    BddBelow (parallelFeasibleErrors phase n q f) := ⟨0,fun _ h => h.1⟩

 theorem parallelAverageFeasibleErrors_bddBelow (phase : Bool) (n q : ℕ) (f : Cube n → Bool) :
    BddBelow (parallelAverageFeasibleErrors phase n q f) := ⟨0,fun _ h => h.1⟩

 theorem one_mem_parallelFeasibleErrors (n q : ℕ) (f : Cube n → Bool) :
    (1:ℝ) ∈ parallelFeasibleErrors false n q f := by
  let j0 : BatchWorkspace n q 1 := (fun _ => false,(0,fun _ => none))
  let v : BatchWorkspace n q 1 → ℂ := fun j => if j=j0 then 1 else 0
  have hv : (∑ j,Complex.normSq (v j))=1 := by simp [v]
  let G : BinaryInstrument (BatchWorkspace n q 1) := ⟨1,0,by simp⟩
  refine ⟨by norm_num,1,by norm_num,v,hv,G,fun x => ?_⟩
  have hm := batchOutputMass_bit_sum_one n q 1 v hv G x
  have h0 := batchOutputMass_nonneg false G.zero v x
  have h1 := batchOutputMass_nonneg false G.one v x
  cases hf : f x <;> simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false,ite_true] <;> linarith

/-- The same algorithm's average error never exceeds a certified worst-input error. -/
theorem parallelAverageFeasibleErrors_of_worst (n q : ℕ) (f : Cube n → Bool) (e : ℝ)
    (he : e ∈ parallelFeasibleErrors false n q f) :
    e ∈ parallelAverageFeasibleErrors false n q f := by
  obtain ⟨he,m,hm,v,hv,G,herr⟩ := he
  refine ⟨he,m,hm,v,hv,G,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => herr x)
  have hmul := mul_le_mul_of_nonneg_left hh (show 0≤(2:ℝ)^(-(n:ℤ)) by positivity)
  simpa [Finset.sum_const,Fintype.card_pi,_root_.zpow_neg,zpow_natCast,mul_assoc] using hmul

 theorem parallelFeasibleErrors_nonempty (n q : ℕ) (f : Cube n → Bool) :
    (parallelFeasibleErrors false n q f).Nonempty := ⟨1,one_mem_parallelFeasibleErrors n q f⟩

 theorem parallelAverageFeasibleErrors_nonempty (n q : ℕ) (f : Cube n → Bool) :
    (parallelAverageFeasibleErrors false n q f).Nonempty :=
  ⟨1,parallelAverageFeasibleErrors_of_worst n q f 1 (one_mem_parallelFeasibleErrors n q f)⟩

 theorem parallelAverageError_le_parallelError (n q : ℕ) (f : Cube n → Bool) :
    parallelAverageError n q f≤parallelError n q f := by
  apply le_csInf (parallelFeasibleErrors_nonempty n q f)
  intro e he
  exact csInf_le (parallelAverageFeasibleErrors_bddBelow false n q f)
    (parallelAverageFeasibleErrors_of_worst n q f e he)

/-- Transfer a proved universal canonical lower bound to the optimal average
error of all literal simultaneous bit-query algorithms. -/
theorem parallelAverageError_lower_of_canonical (n q : ℕ) (f : Cube n → Bool) (L : ℝ)
    (hL : ∀ (u : RetainedFourier n q → ℝ)
      (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ),
      (∀ S,0≤u S) → (∑ S,(u S)^2)=1 → E.PosSemidef → (1-E).PosSemidef →
        L≤canonicalAverageError (fun x => bitSign (f x)) q E u) :
    L≤parallelAverageError n q f := by
  apply le_csInf (parallelAverageFeasibleErrors_nonempty n q f)
  rintro e ⟨he,m,hm,v,hv,G,herr⟩
  obtain ⟨u,E,hu,hunit,hE,hEc,hp⟩ := bit_batch_canonical_average n q m f v hv G
  rw [hp] at herr
  exact (hL u E hu hunit hE hEc).trans herr

#print axioms bit_batch_canonical_average
#print axioms parallelAverageError_lower_of_canonical
end AiMath.Quantum
