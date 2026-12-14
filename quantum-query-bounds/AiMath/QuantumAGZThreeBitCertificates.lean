module

public import AiMath.QuantumAGZThreeBit
public import AiMath.QuantumQueryInterrogation
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! Exact rational PSD Gram certificates from Montanaro–Jozsa–Mitchison,
§§6.2.1–6.2.2, arXiv:1111.0475. The published vectors are not orthonormal;
these weighted rank-one decompositions were obtained by exact Gram–Schmidt.
All identities below are checked by Lean's kernel over the rationals. -/
namespace AiMath.QuantumAGZThreeBitCertificates
open AiMath.Quantum AiMath.QuantumAGZThreeBit
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The paper numbers its active query bits in the opposite order. -/
def paperIndex : Option (Fin 3) →Fin 4
  | none =>0
  | some i =>⟨3-i.val,by omega⟩

def phaseQ (i : Option (Fin 3)) (x : Cube 3) : ℚ :=
  match i with | none =>1 | some j =>if x j then -1 else 1

 theorem phaseQ_cast (i : Option (Fin 3)) (x : Cube 3) :
    (phaseQ i x:ℝ)=optionPhase i x := by
  cases i with
  | none =>simp [phaseQ,optionPhase]
  | some j =>simp [phaseQ,optionPhase,bitSign]; split <;> norm_num

def andorCoefficient : Fin 4→Fin 3→ℚ :=
  ![![(3/8),(1/12),(1/24)],
    ![(1/8),(1/8),0],
    ![(1/8),(1/8),0],
    ![(3/16),(1/16),0]]

def andorVector : Fin 4→Fin 3→Fin 8→ℚ :=
  ![![![1,1,1,1,0,0,0,0],![-1,1,-1,1,0,2,0,2],![-1,-2,2,1,0,-1,3,2]],
    ![![1,0,0,-1,2,1,1,0],![-1,0,-1,0,0,1,0,1],![0,0,0,0,0,0,0,0]],
    ![![1,0,0,-1,2,1,1,0],![-1,-1,0,0,0,0,1,1],![0,0,0,0,0,0,0,0]],
    ![![0,1,0,1,0,1,0,1],![0,-1,2,1,0,-1,2,1],![0,0,0,0,0,0,0,0]]]

def andorQ (i : Option (Fin 3)) (x y : Cube 3) : ℚ :=
  ∑t : Fin 3,andorCoefficient (paperIndex i) t *
    andorVector (paperIndex i) t ⟨inputCode x,by unfold inputCode; have hx0: (x 0).toNat≤1:=Bool.toNat_le (x 0); have hx1: (x 1).toNat≤1:=Bool.toNat_le (x 1); have hx2: (x 2).toNat≤1:=Bool.toNat_le (x 2); omega⟩ *
    andorVector (paperIndex i) t ⟨inputCode y,by unfold inputCode; have hy0: (y 0).toNat≤1:=Bool.toNat_le (y 0); have hy1: (y 1).toNat≤1:=Bool.toNat_le (y 1); have hy2: (y 2).toNat≤1:=Bool.toNat_le (y 2); omega⟩

 theorem andor_coefficients_nonneg : ∀i t,0≤andorCoefficient i t := by decide +kernel

 theorem andor_sum_Q : ∀x y : Cube 3,
    ∑i : Option (Fin 3),andorQ i x y=(1/4:ℚ)*∑i : Option (Fin 3),phaseQ i x*phaseQ i y := by decide +kernel

 theorem andor_cross_Q : ∀x y : Cube 3,table 224 x≠table 224 y→
    ∑i : Option (Fin 3),phaseQ i x*phaseQ i y*andorQ i x y=0 := by decide +kernel

noncomputable def andorMatrix (i : Option (Fin 3)) : Matrix (Cube 3) (Cube 3) ℝ :=
  fun x y=>(andorQ i x y:ℝ)

 theorem andor_sum (x y : Cube 3) :
    ∑i : Option (Fin 3),andorMatrix i x y=(1/(3+1:ℝ))*∑i : Option (Fin 3),optionPhase i x*optionPhase i y := by
  have h:=(congrArg (fun z : ℚ=>(z:ℝ)) (andor_sum_Q x y))
  simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    phaseQ_cast,andorMatrix,show (3:ℝ)+1=4 by norm_num] using h

 theorem andor_cross (x y : Cube 3) (hxy : table 224 x≠table 224 y) :
    ∑i : Option (Fin 3),optionPhase i x*optionPhase i y*andorMatrix i x y=0 := by
  have h:=(congrArg (fun z : ℚ=>(z:ℝ)) (andor_cross_Q x y hxy))
  simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_zero,phaseQ_cast,andorMatrix,show (3:ℝ)+1=4 by norm_num] using h

def residualCoefficient : Fin 4→Fin 3→ℚ :=
  ![![(1/8),(1/16),(1/16)],
    ![(1/8),(1/16),(1/16)],
    ![(1/24),(3/16),(1/48)],
    ![(1/24),(3/16),(1/48)]]

def residualVector : Fin 4→Fin 3→Fin 8→ℚ :=
  ![![![-2,-1,-1,0,-1,0,0,1],![0,0,-1,-1,2,2,1,1],![0,0,1,1,0,0,1,1]],
    ![![-2,-1,-1,0,-1,0,0,1],![0,-1,2,1,-1,-2,1,0],![0,-1,0,-1,1,0,1,0]],
    ![![0,1,1,2,1,2,2,3],![0,-1,0,-1,1,0,1,0],![0,-1,2,1,-1,-2,1,0]],
    ![![0,3,-1,2,-1,2,-2,1],![0,0,1,1,0,0,1,1],![0,0,-1,-1,2,2,1,1]]]

def residualQ (i : Option (Fin 3)) (x y : Cube 3) : ℚ :=
  ∑t : Fin 3,residualCoefficient (paperIndex i) t *
    residualVector (paperIndex i) t ⟨inputCode x,by unfold inputCode; have hx0: (x 0).toNat≤1:=Bool.toNat_le (x 0); have hx1: (x 1).toNat≤1:=Bool.toNat_le (x 1); have hx2: (x 2).toNat≤1:=Bool.toNat_le (x 2); omega⟩ *
    residualVector (paperIndex i) t ⟨inputCode y,by unfold inputCode; have hy0: (y 0).toNat≤1:=Bool.toNat_le (y 0); have hy1: (y 1).toNat≤1:=Bool.toNat_le (y 1); have hy2: (y 2).toNat≤1:=Bool.toNat_le (y 2); omega⟩

 theorem residual_coefficients_nonneg : ∀i t,0≤residualCoefficient i t := by decide +kernel

 theorem residual_sum_Q : ∀x y : Cube 3,
    ∑i : Option (Fin 3),residualQ i x y=(1/4:ℚ)*∑i : Option (Fin 3),phaseQ i x*phaseQ i y := by decide +kernel

 theorem residual_cross_Q : ∀x y : Cube 3,table 194 x≠table 194 y→
    ∑i : Option (Fin 3),phaseQ i x*phaseQ i y*residualQ i x y=0 := by decide +kernel

noncomputable def residualMatrix (i : Option (Fin 3)) : Matrix (Cube 3) (Cube 3) ℝ :=
  fun x y=>(residualQ i x y:ℝ)

 theorem residual_sum (x y : Cube 3) :
    ∑i : Option (Fin 3),residualMatrix i x y=(1/(3+1:ℝ))*∑i : Option (Fin 3),optionPhase i x*optionPhase i y := by
  have h:=(congrArg (fun z : ℚ=>(z:ℝ)) (residual_sum_Q x y))
  simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    phaseQ_cast,residualMatrix,show (3:ℝ)+1=4 by norm_num] using h

 theorem residual_cross (x y : Cube 3) (hxy : table 194 x≠table 194 y) :
    ∑i : Option (Fin 3),optionPhase i x*optionPhase i y*residualMatrix i x y=0 := by
  have h:=(congrArg (fun z : ℚ=>(z:ℝ)) (residual_cross_Q x y hxy))
  simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_zero,phaseQ_cast,residualMatrix,show (3:ℝ)+1=4 by norm_num] using h

 theorem andor_posSemidef (i : Option (Fin 3)) : (andorMatrix i).PosSemidef := by
  let w : Fin 3→Cube 3→ℝ :=fun t x=>
    (andorVector (paperIndex i) t ⟨inputCode x,by unfold inputCode; have hx0: (x 0).toNat≤1:=Bool.toNat_le (x 0); have hx1: (x 1).toNat≤1:=Bool.toNat_le (x 1); have hx2: (x 2).toNat≤1:=Bool.toNat_le (x 2); omega⟩:ℝ)
  have heq : andorMatrix i=∑t : Fin 3,
      (andorCoefficient (paperIndex i) t:ℝ) •Matrix.vecMulVec (w t) (w t) := by
    ext x y
    simp only [andorMatrix,andorQ,Rat.cast_sum,Rat.cast_mul,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,w,mul_assoc]
  rw [heq]
  apply Matrix.posSemidef_sum
  intro t _
  have hv : (Matrix.vecMulVec (w t) (w t)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w t)
  apply hv.smul
  exact_mod_cast andor_coefficients_nonneg (paperIndex i) t

#print axioms andor_sum
#print axioms andor_cross
#print axioms andor_posSemidef

 theorem residual_posSemidef (i : Option (Fin 3)) : (residualMatrix i).PosSemidef := by
  let w : Fin 3→Cube 3→ℝ :=fun t x=>
    (residualVector (paperIndex i) t ⟨inputCode x,by unfold inputCode; have hx0: (x 0).toNat≤1:=Bool.toNat_le (x 0); have hx1: (x 1).toNat≤1:=Bool.toNat_le (x 1); have hx2: (x 2).toNat≤1:=Bool.toNat_le (x 2); omega⟩:ℝ)
  have heq : residualMatrix i=∑t : Fin 3,
      (residualCoefficient (paperIndex i) t:ℝ) •Matrix.vecMulVec (w t) (w t) := by
    ext x y
    simp only [residualMatrix,residualQ,Rat.cast_sum,Rat.cast_mul,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,w,mul_assoc]
  rw [heq]
  apply Matrix.posSemidef_sum
  intro t _
  have hv : (Matrix.vecMulVec (w t) (w t)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w t)
  apply hv.smul
  exact_mod_cast residual_coefficients_nonneg (paperIndex i) t

#print axioms residual_sum
#print axioms residual_cross
#print axioms residual_posSemidef

end AiMath.QuantumAGZThreeBitCertificates
