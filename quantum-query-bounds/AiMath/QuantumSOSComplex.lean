module

public import AiMath.QuantumSOSWorstError
public import AiMath.QuantumQueryComplexRestriction

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem isSOS_fintype {κ : Type*} [Fintype κ]
    (V : Submodule ℝ (ι → ℝ)) (v : κ → ι → ℝ) (hv : ∀j,v j∈V) :
    isSOS V (fun i => ∑ j,(v j i)^2) := by
  classical
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ,fun j => v (e.symm j),fun j => hv _,?_⟩
  intro i
  exact (Equiv.sum_comp e.symm (fun j => (v j i)^2)).symm

/-- Sums of squared moduli of amplitudes in the complexified projection range. -/
def isComplexSOS (P : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → ι → ℂ),
    (∀j,realMatrixComplexLinear P (v j)=v j) ∧
    ∀i,p i=∑j,Complex.normSq (v j i)

/-- Complex amplitudes and real sums of squares give exactly the same cone. -/
theorem isComplexSOS_iff (P : Matrix ι ι ℝ) (hP : P*P=P) (p : ι → ℝ) :
    isComplexSOS P p ↔ isSOS (LinearMap.range P.mulVecLin) p := by
  classical
  constructor
  · rintro ⟨m,v,hv,hp⟩
    let a : Fin m × Bool → ι → ℝ := fun jb i =>
      if jb.2 then (v jb.1 i).re else (v jb.1 i).im
    have ha : ∀j,a j∈LinearMap.range P.mulVecLin := by
      rintro ⟨j,b⟩
      have hr : P *ᵥ (fun i => (v j i).re)=fun i => (v j i).re := by
        ext i
        have h := congrArg (fun f : ι → ℂ => (f i).re) (hv j)
        simpa [realMatrixComplexLinear,Matrix.mulVec,dotProduct] using h
      have hi : P *ᵥ (fun i => (v j i).im)=fun i => (v j i).im := by
        ext i
        have h := congrArg (fun f : ι → ℂ => (f i).im) (hv j)
        simpa [realMatrixComplexLinear,Matrix.mulVec,dotProduct] using h
      cases b
      · exact ⟨fun i => (v j i).im,hi⟩
      · exact ⟨fun i => (v j i).re,hr⟩
    have he : p=fun i => ∑j,(a j i)^2 := by
      funext i
      rw [hp i,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      simp [a,Complex.normSq_apply,pow_two,add_comm]
    rw [he]
    exact isSOS_fintype _ a ha
  · rintro ⟨m,v,hv,hp⟩
    refine ⟨m,fun j i => (v j i : ℂ),?_,?_⟩
    · intro j
      obtain ⟨x,hx⟩ := hv j
      have hfix : P *ᵥ v j=v j := by
        rw [← hx,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hP]
      ext i
      have h := congrFun hfix i
      change (∑k,(P i k : ℂ)*(v j k : ℂ))=(v j i : ℂ)
      exact_mod_cast h
    · intro i
      rw [hp i]
      apply Finset.sum_congr rfl
      intro j _
      simp [Complex.normSq_apply,pow_two]

#print axioms isComplexSOS_iff
end AiMath.Quantum
