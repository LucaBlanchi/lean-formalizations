module

public import AiMath.QuantumQueryRealPOVM
public import AiMath.QuantumQueryInterrogation
public import AiMath.QuantumAGZGramUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

noncomputable def gramPhase {n : ℕ} {κ : Type*} [Fintype κ]
    (label : κ→Option (Fin n)) (x : Cube n) (v : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun k => (optionPhase (label k) x:ℂ)*v k)

/-- A real PSD matrix supplies actual complex column vectors with that Gram
matrix. This is proved by Gram factorization, not a square-root assumption. -/
theorem real_psd_columns {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Matrix Ω Ω ℝ) (hM : M.PosSemidef) :
    ∃ B : Matrix Ω Ω ℝ, ∀ x y, (∑ z,(B z y:ℂ)*star (B z x:ℂ))=(M x y:ℂ) := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have he : M=B.transpose*B := by simpa [Matrix.star_eq_conjTranspose] using hB
  refine ⟨B,fun x y=>?_⟩
  rw [he]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,star_trivial,Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Concrete phase-labelled vector data extracted from the certificate. -/
theorem two_query_gram_vector_data (n : ℕ) (f : Cube n→Bool)
    (M : Option (Fin n)→Matrix (Cube n) (Cube n) ℝ)
    (hM : ∀ i,(M i).PosSemidef)
    (hsum : ∀ x y,∑ i,M i x y=(1/(n+1:ℝ))*∑ i,optionPhase i x*optionPhase i y)
    (hcross : ∀ x y,f x≠f y→∑ i,optionPhase i x*optionPhase i y*M i x y=0) :
    ∃ (a : EuclideanSpace ℂ (Option (Fin n)×Cube n))
      (b : Cube n→EuclideanSpace ℂ (Option (Fin n)×Cube n)),
      ‖a‖=1 ∧
      (∀ x y,inner ℂ (gramPhase Prod.fst x a) (gramPhase Prod.fst y a)=inner ℂ (b x) (b y)) ∧
      (∀ x y,f x≠f y→inner ℂ (gramPhase Prod.fst x (b x)) (gramPhase Prod.fst y (b y))=0) := by
  classical
  choose B hB using fun i=>real_psd_columns (M i) (hM i)
  let c : ℝ := (Real.sqrt (n+1:ℝ))⁻¹
  let x₀ : Cube n := fun _=>false
  let a : EuclideanSpace ℂ (Option (Fin n)×Cube n) :=
    WithLp.toLp 2 (fun k => if k.2=x₀ then (c:ℂ) else 0)
  let b : Cube n→EuclideanSpace ℂ (Option (Fin n)×Cube n) :=
    fun x => WithLp.toLp 2 (fun k => (B k.1 k.2 x:ℂ))
  have hc : c^2=1/(n+1:ℝ) := by
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    simp
  have ha : ‖a‖=1 := by
    have hs : ‖a‖^2=1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ k : Option (Fin n)×Cube n, ‖if k.2=x₀ then (c:ℂ) else 0‖^2)=1
      rw [Fintype.sum_prod_type]
      have he : (∑ y : Cube n, ‖if y=x₀ then (c:ℂ) else 0‖^2)=c^2 := by
        simp [apply_ite,Complex.norm_real,Real.norm_eq_abs]
      simp_rw [he]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [hc]
      simpa only [one_div] using mul_inv_cancel₀ (show (n+1:ℝ)≠0 by positivity)
    nlinarith [norm_nonneg a]
  have hb (x y : Cube n) : inner ℂ (b x) (b y)=((∑ i,M i x y:ℝ):ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,b,
      WithLp.ofLp_toLp,Pi.star_apply]
    simp_rw [hB]
    simp
  have hfirst (x y : Cube n) :
      inner ℂ (gramPhase Prod.fst x a) (gramPhase Prod.fst y a)=
        (((1/(n+1:ℝ))*∑ i,optionPhase i x*optionPhase i y:ℝ):ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,
      gramPhase,a,WithLp.ofLp_toLp,Pi.star_apply]
    have he (i : Option (Fin n)) :
        (∑ y' : Cube n, ((optionPhase i y:ℂ)*(if y'=x₀ then (c:ℂ) else 0))*
          star ((optionPhase i x:ℂ)*(if y'=x₀ then (c:ℂ) else 0)))=
        ((c^2*(optionPhase i x*optionPhase i y):ℝ):ℂ) := by
      simp [mul_ite,ite_mul]
      ring
    simp_rw [he]
    rw [hc]
    simp only [Complex.ofReal_mul,Complex.ofReal_sum]
    rw [Finset.mul_sum]
  refine ⟨a,b,ha,fun x y=>?_,fun x y hxy=>?_⟩
  · rw [hfirst,hb,hsum]
  · have hs : inner ℂ (gramPhase Prod.fst x (b x)) (gramPhase Prod.fst y (b y))=
        ((∑ i,optionPhase i x*optionPhase i y*M i x y:ℝ):ℂ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,
        gramPhase,b,WithLp.ofLp_toLp,Pi.star_apply]
      have he (i : Option (Fin n)) :
          (∑ z : Cube n, ((optionPhase i y:ℂ)*(B i z y:ℂ))*
            star ((optionPhase i x:ℂ)*(B i z x:ℂ)))=
          ((optionPhase i x*optionPhase i y*M i x y:ℝ):ℂ) := by
        calc
          _ = ((optionPhase i x:ℂ)*(optionPhase i y:ℂ))*
              (∑ z : Cube n,(B i z y:ℂ)*star (B i z x:ℂ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z _
            simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
            ring
          _ = _ := by rw [hB]; simp
      simp_rw [he]
      simp
    rw [hs,hcross x y hxy,Complex.ofReal_zero]

#print axioms two_query_gram_vector_data
end AiMath.Quantum
