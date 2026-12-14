module

public import AiMath.QuantumQueryParityFrameGeometry
public import AiMath.QuantumQueryErrorCompression

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def paritySubset {n : ℕ} (A : Finset (EvenCube n)) : Finset (Cube n) :=
  A.map ⟨Subtype.val,Subtype.val_injective⟩

 theorem paritySubset_card {n : ℕ} (A : Finset (EvenCube n)) :
    (paritySubset A).card=A.card := Finset.card_map _

 theorem paritySubset_nonempty {n : ℕ} (A : Finset (EvenCube n)) (h : A.Nonempty) :
    (paritySubset A).Nonempty := h.map

 theorem sum_eq_even_of_support {n : ℕ} (g : Cube n → ℝ)
    (hg : ∀x,walsh Finset.univ x≠1 → g x=0) :
    (∑x,g x)=∑x : EvenCube n,g x.1 := by
  rw [evenCube_sum n g]
  symm
  apply Finset.sum_subset (Finset.subset_univ (evenInputs n))
  intro x hx hxn
  apply hg x
  simpa only [evenInputs,Finset.mem_filter,Finset.mem_univ,true_and] using hxn

 theorem quadratic_eq_even_of_support {n : ℕ} (M : Matrix (Cube n) (Cube n) ℝ)
    (v : Cube n → ℝ) (hv : ∀x,walsh Finset.univ x≠1 → v x=0) :
    v ⬝ᵥ (M*ᵥv)=(fun x : EvenCube n =>v x.1) ⬝ᵥ
      (M.submatrix Subtype.val Subtype.val*ᵥ(fun x : EvenCube n =>v x.1)) := by
  simp only [dotProduct,Matrix.mulVec,Matrix.submatrix_apply]
  rw [sum_eq_even_of_support (fun x =>v x*(∑y,M x y*v y))
    (fun x hx =>by rw [hv x hx,zero_mul])]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  exact sum_eq_even_of_support (fun y =>M x.1 y*v y)
    (fun y hy =>by rw [hv y hy,mul_zero])

/-- An actual large parity patch from a frame partition supplies the
physical compression inequality, with no spectral-norm assumption added. -/
theorem quantumError_parity_compression (n q : ℕ) (hq : n/2≤q)
    (A : Finset (EvenCube n)) (hA : A.Nonempty) (η : ℝ)
    (hη : 0≤η) (hη1 : η<1)
    (hframe : ∀v : EvenCube n → ℝ,(∀x,x∉A→v x=0) →
      v ⬝ᵥ (parityDoubleProjection n q*ᵥv)≤η*(v ⬝ᵥv)) :
    (1-(1+η)/2)*(A.card:ℝ)/
      ((1-(1+η)/2)*(A.card:ℝ)+(1+η)/2*((Fintype.card (Cube n):ℝ)-A.card))≤
      quantumError n q (fun x =>decide (x∈paritySubset A)) := by
  have hβ : 0≤(1+η)/2 := by linarith
  have hβ1 : (1+η)/2<1 := by linarith
  have hh := quantumError_compression n q (paritySubset A) ((1+η)/2)
    hβ hβ1 (paritySubset_nonempty A hA)
  rw [paritySubset_card] at hh
  apply hh
  intro v hv
  have hve : ∀x,walsh Finset.univ x≠1 →v x=0 := by
    intro x hx
    apply hv x
    intro hm
    obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hm
    exact hx (hyx ▸ y.property)
  have heA : ∀x : EvenCube n,x∉A →v x.1=0 := by
    intro x hx
    apply hv x.1
    intro hm
    obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hm
    have heq : y=x := Subtype.ext hyx
    exact hx (heq ▸ hy)
  let w : EvenCube n → ℝ := fun x =>v x.1
  have hform := hframe w heA
  have hnorm : v ⬝ᵥv=w ⬝ᵥw := by
    exact sum_eq_even_of_support (fun x =>v x*v x)
      (fun x hx =>by rw [hve x hx,zero_mul])
  rw [quadratic_eq_even_of_support (cutoffMatrix n q) v hve]
  change w ⬝ᵥ(parityRestrictedProjection n q*ᵥw)≤((1+η)/2)*(v ⬝ᵥv)
  rw [parityRestrictedProjection_formula n q hq,Matrix.smul_mulVec,
    Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_smul,dotProduct_add,hnorm]
  simp only [smul_eq_mul]
  nlinarith

#print axioms quantumError_parity_compression
end AiMath.Quantum
