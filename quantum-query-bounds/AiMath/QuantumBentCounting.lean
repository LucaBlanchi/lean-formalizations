module

public import AiMath.QuantumBentQuadratic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Classical OdlyzkoPoonen

theorem symmetricQuadratic_succ {n : ℕ} (x : Fin (n+1) → ZMod 2) :
    symmetricQuadratic x=symmetricQuadratic (fun i : Fin n => x i.castSucc)+
      (∑ i : Fin n,x i.castSucc)*x (Fin.last n) := by
  have hlast (j : Fin (n+1)) : ¬Fin.last n<j := by
    change ¬n<j.val
    omega
  simp only [symmetricQuadratic,Fin.sum_univ_castSucc,Fin.castSucc_lt_last,ite_true,
    hlast,ite_false,Finset.sum_const_zero,add_zero,Fin.castSucc_lt_castSucc_iff,
    Finset.sum_add_distrib,Finset.sum_mul]

 theorem trueBitCount_castSucc {n : ℕ} (w : Fin (n+1) → Bool) :
    trueBitCount w=trueBitCount (fun i : Fin n => w i.castSucc)+(if w (Fin.last n) then 1 else 0) := by
  have hc {m : ℕ} (v : Fin m → Bool) : trueBitCount v=∑ i,if v i then 1 else 0 := by
    simp [trueBitCount]
  simp only [hc,Fin.sum_univ_castSucc]

theorem boolField_sum_count {n : ℕ} (w : Cube n) :
    (∑ i,boolField (w i))=(trueBitCount w:ZMod 2) := by
  unfold trueBitCount boolField
  simp [Nat.cast_sum]

/-- The algebraic quadratic form is literally binomial(Hamming weight,2)
modulo two, identifying the explicit example in the manuscript. -/
theorem symmetricQuadratic_eq_choose_count (n : ℕ) (w : Cube n) :
    symmetricQuadratic (fun i => boolField (w i))=(Nat.choose (trueBitCount w) 2:ZMod 2) := by
  induction n with
  | zero => simp [symmetricQuadratic,trueBitCount]
  | succ n ih =>
    rw [symmetricQuadratic_succ,ih,boolField_sum_count,trueBitCount_castSucc]
    cases hw : w (Fin.last n)
    · simp [boolField,hw]
    · simp only [hw,ite_true,boolField,Bool.true_eq,↓reduceIte,mul_one]
      rw [Nat.choose_succ_succ',Nat.choose_one_right,Nat.cast_add]
      ring

#print axioms symmetricQuadratic_eq_choose_count
end AiMath.Quantum
