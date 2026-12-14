module

public import AiMath.QuantumQueryBentClassVector

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem walsh_quadratic_smul {n : ℕ} {κ : Type*} [Fintype κ]
    (E : Matrix κ κ ℝ) (v : κ→ℝ) (x : Cube n) :
    (walsh Finset.univ x •v) ⬝ᵥ(E*ᵥ(walsh Finset.univ x •v))=v ⬝ᵥ(E*ᵥv) := by
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  rw [←mul_assoc,walsh_sq,one_mul]

 theorem parityClassVector_quadratic_le {n q : ℕ}
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ) (hE : E.PosSemidef)
    (u : RetainedFourier n q→ℝ) (A : Finset (Cube n)) (e : ℝ)
    (he : ∀x∈A,canonicalParallelAcceptance q E u x≤e) :
    parityClassVector u A ⬝ᵥ(E*ᵥparityClassVector u A)≤(A.card:ℝ)^2*e := by
  have hh := psd_quadratic_sum_le_card E hE A
    (fun x=>walsh Finset.univ x •canonicalParallelState q u x)
  simp only [walsh_quadratic_smul] at hh
  change parityClassVector u A ⬝ᵥ(E*ᵥparityClassVector u A)≤
    (A.card:ℝ)*∑x∈A,canonicalParallelAcceptance q E u x at hh
  calc
    _ ≤ _ := hh
    _ ≤ (A.card:ℝ)*∑x∈A,e := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (Nat.cast_nonneg _)
    _ = _ := by simp [pow_two]; ring

/-- The two equivalent class expressions for w force the sum of the two
measurement errors to dominate its squared mass. -/
theorem bent_canonical_error_lower {n q : ℕ} (hq : q<n)
    (u : RetainedFourier n q→ℝ) (hunit : ∑S,(u S)^2=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) (f : Cube n→Bool)
    (hflat : ∀S,(fourier (fun x=>bitSign (f x)) S)^2=1/(2:ℝ)^n)
    (e : ℝ) (herr : ∀x,(if f x then canonicalParallelAcceptance q E u x else
      1-canonicalParallelAcceptance q E u x)≤e) :
    1/(2*((2:ℝ)^n+1))≤e := by
  let A := positiveSignClass f
  let w := parityClassVector u A
  have hA : ∀x∈A,canonicalParallelAcceptance q (1-E) u x≤e := by
    intro x hx
    have hf : f x=false := by simpa [A,positiveSignClass] using hx
    have hh := herr x
    rw [hf] at hh
    simp only [Bool.false_eq_true,ite_false] at hh
    change canonicalParallelState q u x ⬝ᵥ((1-E)*ᵥcanonicalParallelState q u x)≤e
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,canonicalParallelState_norm_square,hunit]
    exact hh
  have hB : ∀x∈Aᶜ,canonicalParallelAcceptance q E u x≤e := by
    intro x hx
    have hf : f x=true := by
      have hn : f x≠false := by simpa [A,positiveSignClass] using hx
      cases hf : f x <;> simp_all
    simpa [hf] using herr x
  have hqa := parityClassVector_quadratic_le (1-E) hEc u A e hA
  have hqb := parityClassVector_quadratic_le E hE u Aᶜ e hB
  rw [parityClassVector_complement hq u A] at hqb
  simp only [Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at hqb
  have hmass := parityClassVector_norm_square hq u hunit f hflat
  have hc := bent_class_square_sum f (hflat ∅)
  change w ⬝ᵥ((1-E)*ᵥw)≤(A.card:ℝ)^2*e at hqa
  change w ⬝ᵥ(E*ᵥw)≤((Aᶜ).card:ℝ)^2*e at hqb
  have hsum : w ⬝ᵥw≤((A.card:ℝ)^2+((Aᶜ).card:ℝ)^2)*e := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at hqa
    linarith
  change w ⬝ᵥw=(2:ℝ)^n/4 at hmass
  rw [hmass] at hsum
  change (A.card:ℝ)^2+((Aᶜ).card:ℝ)^2=(2:ℝ)^n*((2:ℝ)^n+1)/2 at hc
  rw [hc] at hsum
  have hN : 0<(2:ℝ)^n := by positivity
  apply (div_le_iff₀ (by positivity : 0<2*((2:ℝ)^n+1))).2
  nlinarith [hsum]

#print axioms bent_canonical_error_lower
end AiMath.Quantum
