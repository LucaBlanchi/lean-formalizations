module

public import AiMath.QuantumBentExample
public import AiMath.QuantumQuerySingletonMissingCharacter

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

noncomputable def positiveSignClass {n : ℕ} (f : Cube n→Bool) : Finset (Cube n) :=
  Finset.univ.filter (fun x=>f x=false)

 theorem positiveSignClass_sum {n : ℕ} (f : Cube n→Bool) (h : Cube n→ℝ) :
    (∑x∈positiveSignClass f,h x)=(1/2:ℝ)*
      ((∑x,h x)+(∑x,bitSign (f x)*h x)) := by
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  rw [positiveSignClass,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  cases hf : f x <;> simp [hf,bitSign] <;> ring

 theorem bent_class_coefficient {n : ℕ} (f : Cube n→Bool)
    (S : Finset (Fin n)) (hS : S≠Finset.univ) :
    (∑x∈positiveSignClass f,walsh Finset.univ x*walsh S x)=
      ((2:ℝ)^n/2)*fourier (fun x=>bitSign (f x)) (Finset.univ ∆ S) := by
  rw [positiveSignClass_sum,walsh_orthogonality]
  have hne : (Finset.univ : Finset (Fin n))≠S := Ne.symm hS
  rw [if_neg hne,zero_add]
  simp only [fourier,_root_.zpow_neg,zpow_natCast]
  simp_rw [←walsh_mul Finset.univ S]
  have hN : (2:ℝ)^n≠0 := by positivity
  field_simp [hN]

 theorem positiveSignClass_signsum {n : ℕ} (f : Cube n→Bool) :
    (∑x,bitSign (f x))=2*(positiveSignClass f).card-(2:ℝ)^n := by
  have hh := positiveSignClass_sum f (fun _=>1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  have hc : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by simp [Cube]
  rw [hc] at hh
  linarith

 theorem bent_class_square_sum {n : ℕ} (f : Cube n→Bool)
    (hflat : (fourier (fun x=>bitSign (f x)) ∅)^2=1/(2:ℝ)^n) :
    ((positiveSignClass f).card:ℝ)^2+(((positiveSignClass f)ᶜ).card:ℝ)^2=
      (2:ℝ)^n*((2:ℝ)^n+1)/2 := by
  have hN : (2:ℝ)^n≠0 := by positivity
  have hfour : fourier (fun x=>bitSign (f x)) ∅=
      ((2:ℝ)^n)⁻¹*(2*(positiveSignClass f).card-(2:ℝ)^n) := by
    simp only [fourier,_root_.zpow_neg,zpow_natCast,walsh_empty,mul_one]
    rw [positiveSignClass_signsum]
  rw [hfour] at hflat
  have hs : (2*(positiveSignClass f).card-(2:ℝ)^n)^2=(2:ℝ)^n := by
    field_simp [hN] at hflat
    nlinarith [hflat]
  have hc : ((positiveSignClass f).card:ℝ)+(((positiveSignClass f)ᶜ).card:ℝ)=(2:ℝ)^n := by
    have hh := Finset.card_add_card_compl (positiveSignClass f)
    exact_mod_cast (show (positiveSignClass f).card+((positiveSignClass f)ᶜ).card=2^n by simpa [Cube] using hh)
  nlinarith [hs,hc]

#print axioms bent_class_coefficient
#print axioms bent_class_square_sum
end AiMath.Quantum
