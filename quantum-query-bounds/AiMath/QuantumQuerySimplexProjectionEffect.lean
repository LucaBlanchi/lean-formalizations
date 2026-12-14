module

public import AiMath.QuantumQuerySimplexBalancedEffect
public import AiMath.QuantumQuerySimplexFrame
public import AiMath.QuantumQueryProjectionMeasurement

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

 theorem projection_complement_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ ℝ) (hPt : P.transpose=P) (hP : P*P=P) : (1-P).PosSemidef := by
  have ht : (1-P).transpose=1-P := by simp [hPt]
  have hi : (1-P)*(1-P)=1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP]
    abel
  have hh := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,ht,hi] using hh

 theorem simplexColumn_full_frame_matrix (n : ℕ) (hn : 0<n) :
    (((Fintype.card (Cube n):ℝ)-1)/(Fintype.card (Cube n):ℝ)) •
      simplexOuterSum (simplexColumn n) Finset.univ=cutoffMatrix n (n-1) := by
  ext y z
  have hh := simplexColumn_frame n y z
  rw [retainedFraction_one_missing n hn] at hh
  simpa [simplexOuterSum,Matrix.sum_apply,Finset.sum_apply,Matrix.vecMulVec_apply,Cube] using hh

 theorem quadratic_sign_invariant {κ : Type*} [Fintype κ]
    (M : Matrix κ κ ℝ) (v : κ→ℝ) (s : ℝ) (hs : s^2=1) :
    (s •v) ⬝ᵥ(M*ᵥ(s •v))=v ⬝ᵥ(M*ᵥv) := by
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ = s^2*(v ⬝ᵥ(M*ᵥv)) := by ring
    _ = _ := by rw [hs,one_mul]

 theorem simplexColumn_projection_quadratic (n : ℕ) (x : Cube n)
    (M : Matrix (Cube n) (Cube n) ℝ) :
    simplexColumn n x ⬝ᵥ(M*ᵥsimplexColumn n x)=
      projectionColumnState n (n-1) x ⬝ᵥ(M*ᵥprojectionColumnState n (n-1) x) := by
  have hφ : simplexColumn n x=walsh Finset.univ x •projectionColumnState n (n-1) x := by
    ext y
    rw [simplexColumn_physical_output,realInterrogationOutput_projection_normalized]
    simp [projectionColumnState,retainedFraction,cutoffMatrix,Pi.smul_apply,smul_eq_mul]
  rw [hφ]
  exact quadratic_sign_invariant M _ _ (by simpa only [pow_two] using walsh_sq Finset.univ x)

/-- The balanced simplex POVM acts on the concrete physical interrogation
columns, with the same exact error on every input. -/
theorem simplex_projection_effect (n : ℕ) (hn : 0<n) (A : Finset (Cube n))
    (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    ∃E : Matrix (Cube n) (Cube n) ℝ,E.PosSemidef ∧(1-E).PosSemidef ∧
      ∀x,(if x∈A then projectionColumnState n (n-1) x ⬝ᵥ
          ((1-E)*ᵥprojectionColumnState n (n-1) x)
        else projectionColumnState n (n-1) x ⬝ᵥ(E*ᵥprojectionColumnState n (n-1) x))=
        (A.card:ℝ)*(Aᶜ.card:ℝ)/
          ((((2:ℝ)^n)-1)*((A.card:ℝ)^2+(Aᶜ.card:ℝ)^2)) := by
  have hN : 1<(Fintype.card (Cube n):ℝ) := by
    have hc : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by simp [Cube]
    rw [hc]
    exact_mod_cast Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have hg (x y : Cube n) : simplexColumn n x ⬝ᵥsimplexColumn n y=
      if x=y then 1 else -(1/((Fintype.card (Cube n):ℝ)-1)) := by
    simpa [Cube] using simplexColumn_gram n hn x y
  have hW : (1-(((Fintype.card (Cube n):ℝ)-1)/(Fintype.card (Cube n):ℝ)) •
      simplexOuterSum (simplexColumn n) Finset.univ).PosSemidef := by
    rw [simplexColumn_full_frame_matrix n hn]
    exact projection_complement_posSemidef _ (cutoffKernel_isSymm n (n-1)).eq
      (cutoffKernel_idempotent n (n-1))
  obtain ⟨E,hE,hEc,hprob⟩ := simplex_balanced_effect (simplexColumn n) A hA hB hN hg hW
  refine ⟨E,hE,hEc,fun x=>?_⟩
  have hp := hprob x
  rw [simplexColumn_projection_quadratic] at hp
  have hnφ : simplexColumn n x ⬝ᵥsimplexColumn n x=1 := by simpa using hg x x
  have hnψ : projectionColumnState n (n-1) x ⬝ᵥprojectionColumnState n (n-1) x=1 := by
    have hh := simplexColumn_projection_quadratic n x 1
    simp only [Matrix.one_mulVec] at hh
    linarith
  by_cases hx : x∈A
  · simp only [hx,ite_true] at hp ⊢
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,hnψ,hp]
    simp [Cube]
  · simp only [hx,ite_false] at hp ⊢
    simpa [Cube] using hp

#print axioms simplex_projection_effect
end AiMath.Quantum
