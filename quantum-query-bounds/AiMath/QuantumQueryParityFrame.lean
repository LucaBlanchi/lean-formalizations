module

public import AiMath.QuantumQueryParityProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def doubleRepresentatives (n q : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (doubleFrequencies n q).filter (fun S => i ∉ S)

abbrev DoubleRepresentative (n q : ℕ) (i : Fin n) := {S : Finset (Fin n) // S ∈ doubleRepresentatives n q i}

 theorem evenCube_sum (n : ℕ) (f : Cube n → ℝ) :
    (∑ x : EvenCube n,f x.1) = ∑ x ∈ evenInputs n,f x := by
  let e : EvenCube n ≃ (evenInputs n) := {
    toFun := fun x => ⟨x.1,by simp [evenInputs,x.2]⟩
    invFun := fun x => ⟨x.1,(Finset.mem_filter.mp x.2).2⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl }
  calc
    _ = ∑ x : (evenInputs n),f x.1 :=
      Fintype.sum_equiv e (fun x => f x.1) (fun x => f x.1) (fun x => rfl)
    _ = _ := Finset.sum_coe_sort (evenInputs n) f

/-- One normalized even-parity character for each doubly retained complement pair. -/
noncomputable def parityFrame (n q : ℕ) (i : Fin n) :
    Matrix (EvenCube n) (DoubleRepresentative n q i) ℝ :=
  fun x S => Real.sqrt (2/(2:ℝ)^n)*walsh S.1 x.1

 theorem parityFrame_orthonormal (n q : ℕ) (i : Fin n) :
    (parityFrame n q i).transpose*parityFrame n q i=1 := by
  ext S T
  have hscale : (Real.sqrt (2/(2:ℝ)^n))^2=2/(2:ℝ)^n := Real.sq_sqrt (by positivity)
  have hs : i ∉ S.1 := (Finset.mem_filter.mp S.2).2
  have ht : i ∉ T.1 := (Finset.mem_filter.mp T.2).2
  have hcomp : S.1ᶜ ≠ T.1 := by
    intro h
    have hi : i ∈ S.1ᶜ := Finset.mem_compl.mpr hs
    rw [h] at hi
    exact ht hi
  have he : ((parityFrame n q i).transpose*parityFrame n q i) S T =
      (Real.sqrt (2/(2:ℝ)^n))^2*∑ x : EvenCube n,walsh S.1 x.1*walsh T.1 x.1 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,parityFrame,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [he,hscale,evenCube_sum n (fun x => walsh S.1 x*walsh T.1 x),even_walsh_orthogonality]
  by_cases h : S=T
  · subst T
    simp only [ite_true,ite_false,hcomp,Matrix.one_apply_eq]
    field_simp
    ring
  · have hST : S.1≠T.1 := fun hh => h (Subtype.ext hh)
    simp [hST,hcomp,Matrix.one_apply,h]

 theorem doubleRepresentatives_complement (n q : ℕ) (i : Fin n) :
    complementFrequencies (doubleRepresentatives n q i) =
      (doubleFrequencies n q).filter (fun S => i ∈ S) := by
  ext S
  simp [complementFrequencies_mem,doubleRepresentatives,doubleFrequencies,and_comm,and_left_comm,and_assoc]

/-- The two representatives in each double pair contribute equally on even
inputs, so their total character mass is twice the representative mass. -/
theorem doubleFrequency_even_sum (n q : ℕ) (i : Fin n) (x y : EvenCube n) :
    (∑ S ∈ doubleFrequencies n q,walsh S x.1*walsh S y.1) =
      2*∑ S ∈ doubleRepresentatives n q i,walsh S x.1*walsh S y.1 := by
  let R := doubleRepresentatives n q i
  let C := complementFrequencies R
  have hc : C=(doubleFrequencies n q).filter (fun S => i ∈ S) := doubleRepresentatives_complement n q i
  have hu : R ∪ C=doubleFrequencies n q := by
    rw [hc]
    ext S
    simp [R,doubleRepresentatives]
    tauto
  have hd : Disjoint R C := by
    rw [hc]
    apply Finset.disjoint_left.mpr
    intro S hS hC
    exact (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hC).2
  have he := complementFrequencies_even_kernel R x y
  simp only [walshSubsetProjection_kernel] at he
  have he' : (∑ S ∈ C,walsh S x.1*walsh S y.1) =
      ∑ S ∈ R,walsh S x.1*walsh S y.1 :=
    mul_left_cancel₀ (by positivity : ((2:ℝ)^n)⁻¹≠0) he
  rw [← hu,Finset.sum_union hd,he']
  ring

/-- The explicit frame factors the actual restricted double-frequency
projection, without selecting eigenvectors or assuming a factorization. -/
theorem parityFrame_factor (n q : ℕ) (i : Fin n) (x y : EvenCube n) :
    (parityFrame n q i*(parityFrame n q i).transpose) x y =
      walshSubsetProjection (doubleFrequencies n q) x.1 y.1 := by
  have hscale : (Real.sqrt (2/(2:ℝ)^n))^2=2/(2:ℝ)^n := Real.sq_sqrt (by positivity)
  have he : (parityFrame n q i*(parityFrame n q i).transpose) x y =
      (Real.sqrt (2/(2:ℝ)^n))^2*∑ S : DoubleRepresentative n q i,walsh S.1 x.1*walsh S.1 y.1 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,parityFrame,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  rw [he,hscale,Finset.sum_coe_sort (doubleRepresentatives n q i) (fun S => walsh S x.1*walsh S y.1),walshSubsetProjection_kernel,
    doubleFrequency_even_sum n q i x y]
  ring

#print axioms parityFrame_orthonormal
#print axioms parityFrame_factor
end AiMath.Quantum
