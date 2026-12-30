module

public import Proofs.PaleyPolynomial
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

def double (Q : Mat ι) : Mat (ι ⊕ ι) :=
  fromBlocks Q (Q + Complex.I • (1:Mat ι)) (Q - Complex.I • (1:Mat ι)) (-Q)

def twin (U : Mat ι) : Mat (ι ⊕ ι) := fromBlocks U 0 0 U

theorem Conference.double_sq (h : Conference Q) :
    double Q*double Q = ((Fintype.card (ι ⊕ ι):ℂ)-1) • (1:Mat (ι ⊕ ι)) := by
  rw [double,fromBlocks_multiply,Fintype.card_sum,Nat.cast_add,
    ←fromBlocks_one (l:=ι) (m:=ι),fromBlocks_smul,fromBlocks_inj]
  have hi (M : Mat ι) : Complex.I • (Complex.I • M) = -M := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,mul_neg,neg_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,h.sq,smul_sub,smul_add,hi,smul_zero]
  constructor
  · module
  constructor
  · module
  constructor <;> module

theorem Conference.doubled (h : Conference Q) : Conference (double Q) := by
  refine ⟨⟨?_,?_,?_⟩,h.double_sq⟩
  · simp [double,fromBlocks_conjTranspose,h.herm,conjTranspose_smul,sub_eq_add_neg]
  · rintro (i|i) <;> simp [double,h.diag]
  rintro (i|i) (j|j) hij
  · exact h.unimod _ _ (by simpa using hij)
  · by_cases he : i=j
    · subst j;simp [double,h.diag]
    simp [double,he,h.unimod _ _ he]
  · by_cases he : i=j
    · subst j;simp [double,h.diag]
    simp [double,he,h.unimod _ _ he]
  simp [double,h.unimod i j (by simpa using hij)]

theorem twin_unit {U : Mat ι} (h : U*Uᴴ=1) : twin U*(twin U)ᴴ=1 := by
  simp [twin,fromBlocks_multiply,fromBlocks_conjTranspose,h,fromBlocks_one]

theorem twin_rotate {U : Mat ι} (h : U*Uᴴ=1) (Q : Mat ι) :
    twin U*double Q*(twin U)ᴴ=double (U*Q*Uᴴ) := by
  simp [twin,double,fromBlocks_multiply,fromBlocks_conjTranspose,h,Matrix.mul_add,Matrix.mul_sub,
    Matrix.add_mul,Matrix.sub_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem twin_cont {U : ℝ → Mat ι} (h : Continuous U) : Continuous (fun x => twin (U x)) := by
  apply continuous_matrix
  rintro (i|i) (j|j) <;> simp only [twin,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂] <;> fun_prop


end Paley

end ManovaMoments
