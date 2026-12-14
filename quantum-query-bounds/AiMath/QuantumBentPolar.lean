module

public import AiMath.QuantumBentQuadratic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Classical OdlyzkoPoonen

@[simp] theorem binaryCharacter_zero : binaryCharacter 0=1 := by simp [binaryCharacter]
@[simp] theorem binaryCharacter_one : binaryCharacter 1 = -1 := by simp [binaryCharacter]
@[simp] theorem binaryCharacter_square (a : ZMod 2) : binaryCharacter a^2=1 := by
  simp [binaryCharacter]

theorem binaryCharacter_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    binaryCharacter (∑ i∈s,a i)=∏ i∈s,binaryCharacter (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ih]

/-- The polar coefficient vector is nonzero for every nonzero displacement
when the number of variables is even. -/
theorem symmetricPolar_nondegenerate {n : ℕ} (hn : Even n) (z : Cube n)
    (hz : z≠fun _ => false) :
    ∃ i : Fin n, (∑ j,boolField (z j))+boolField (z i)≠0 := by
  by_contra h
  push_neg at h
  let s := ∑ j,boolField (z j)
  have he (i : Fin n) : boolField (z i)=s := by
    have hi := h i
    change s+boolField (z i)=0 at hi
    calc
      boolField (z i) = -s := eq_neg_of_add_eq_zero_right hi
      _ = s := ZModModule.neg_eq_self s
  have hn0 : (n:ZMod 2)=0 := by
    obtain ⟨m,hm⟩ := hn
    rw [hm,Nat.cast_add]
    exact ZModModule.add_self _
  have hs : s=0 := by
    calc
      s = ∑ _i : Fin n,s := by
        change (∑ j,boolField (z j))=∑ _i : Fin n,s
        apply Finset.sum_congr rfl
        intro i _
        exact he i
      _ = 0 := by simp [nsmul_eq_mul,hn0]
  apply hz
  funext i
  have hi : boolField (z i)=0 := (he i).trans hs
  cases hzi : z i
  · rfl
  · simp [boolField,hzi] at hi

noncomputable def symmetricBentSign {n : ℕ} (x : Cube n) : ℝ :=
  binaryCharacter (symmetricQuadratic (fun i => boolField (x i)))

@[simp] theorem symmetricBentSign_sq {n : ℕ} (x : Cube n) : symmetricBentSign x^2=1 :=
  binaryCharacter_square _

/-- Exact derivative of the symmetric quadratic sign. -/
theorem symmetricBentSign_derivative {n : ℕ} (x z : Cube n) :
    symmetricBentSign x*symmetricBentSign (cubeTranslate z x)=
      symmetricBentSign z * ∏ i : Fin n,
        binaryCharacter (boolField (x i)*((∑ j,boolField (z j))+boolField (z i))) := by
  have hvec : (fun i => boolField (cubeTranslate z x i))=
      (fun i => boolField (x i)+boolField (z i)) := by
    funext i
    exact boolField_xor _ _
  have he : (∑ i,boolField (x i))* (∑ i,boolField (z i))+
      ∑ i,boolField (x i)*boolField (z i)=
      ∑ i,boolField (x i)*((∑ j,boolField (z j))+boolField (z i)) := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  unfold symmetricBentSign
  rw [hvec,symmetricQuadratic_polar]
  rw [add_assoc (symmetricQuadratic _+symmetricQuadratic _) _ _,he]
  simp only [binaryCharacter_add,binaryCharacter_sum]
  have hs := binaryCharacter_square (symmetricQuadratic (fun i => boolField (x i)))
  calc
    _ = (binaryCharacter (symmetricQuadratic (fun i => boolField (x i))))^2 *
        (binaryCharacter (symmetricQuadratic (fun i => boolField (z i))) *
          ∏ i : Fin n, binaryCharacter (boolField (x i)*((∑ j,boolField (z j))+boolField (z i)))) := by ring
    _ = _ := by rw [hs]; ring

#print axioms symmetricPolar_nondegenerate
#print axioms symmetricBentSign_derivative
end AiMath.Quantum
