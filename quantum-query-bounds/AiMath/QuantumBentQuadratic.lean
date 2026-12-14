module

public import AiMath.QuantumProbabilitySigns
public import AiMath.QuantumCubePairing
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Classical
open OdlyzkoPoonen

/-- The symmetric quadratic form defining the explicit bent example. -/
def symmetricQuadratic {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j then x i*x j else 0

def boolField (b : Bool) : ZMod 2 := if b then 1 else 0

def binaryCharacter (a : ZMod 2) : ℝ := if a=0 then 1 else -1

@[simp] theorem binaryCharacter_add (a b : ZMod 2) :
    binaryCharacter (a+b)=binaryCharacter a*binaryCharacter b := by
  have hc (v : ZMod 2) : v=0 ∨ v=1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htwo : (1:ZMod 2)+1=0 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
  all_goals first | rw [htwo] | skip
  all_goals norm_num [binaryCharacter]

@[simp] theorem boolField_xor (a b : Bool) : boolField (xor a b)=boolField a+boolField b := by
  cases a <;> cases b <;> decide

/-- Expansion of the polar form; its matrix is I+11ᵀ in characteristic two. -/
theorem symmetricQuadratic_polar {n : ℕ} (x z : Fin n → ZMod 2) :
    symmetricQuadratic (fun i => x i+z i)=symmetricQuadratic x+symmetricQuadratic z+
      (∑ i,x i)*(∑ i,z i)+∑ i,x i*z i := by
  have hcross : (∑ i,∑ j, if i < j then x i*z j+z i*x j else 0)=
      (∑ i,x i)*(∑ i,z i)-∑ i,x i*z i := by
    have hsplit : (∑ i,∑ j,if i < j then x i*z j+z i*x j else 0)=
        (∑ i,∑ j,if i < j then x i*z j else 0)+
        (∑ i,∑ j,if i < j then z i*x j else 0) := by
      simp_rw [ite_add_zero,Finset.sum_add_distrib]
    rw [hsplit]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have he (i j : Fin n) :
        (if i < j then x i*z j else 0)+(if j < i then z j*x i else 0)=
          if i = j then 0 else x i*z j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij,ne_of_lt hij,not_lt_of_ge hij.le]
      · subst j; simp
      · simp [hij,ne_of_gt hij,not_lt_of_ge hij.le,mul_comm]
    simp_rw [←Finset.sum_add_distrib,he]
    have he2 (i j : Fin n) : (if i = j then 0 else x i*z j)=
        x i*z j-(if i = j then x i*z j else 0) := by split_ifs <;> ring
    simp_rw [he2,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  have he (i j : Fin n) :
      (if i < j then (x i+z i)*(x j+z j) else 0)=
      (if i < j then x i*x j else 0)+(if i < j then z i*z j else 0)+
      (if i < j then x i*z j+z i*x j else 0) := by
    split_ifs <;> ring
  simp only [symmetricQuadratic,he,Finset.sum_add_distrib]
  rw [hcross]
  have hn : -(∑ i,x i*z i)=∑ i,x i*z i := by
    exact ZModModule.neg_eq_self _
  rw [sub_eq_add_neg,hn]
  ring

#print axioms symmetricQuadratic_polar
end AiMath.Quantum
