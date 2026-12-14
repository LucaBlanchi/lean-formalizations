module

public import AiMath.LittlewoodSignProbability
public import OdlyzkoPoonen.Probability.EventComplement

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Every coefficient is sampled, including the leading sign. Normalizing
that sign recovers exactly the manuscript's monic probability law. -/
noncomputable def fullSignPolynomial {m : ℕ} (w : Fin m → Bool) : ℤ[X] :=
  ofFn m (fun i => sign (w i))

theorem xor_twice (a b : Bool) : (a^^b)^^b=a := by decide +revert

theorem sign_mul_xor (a b : Bool) : sign b*sign (a^^b)=sign a := by decide +revert

/-- The extra fair bit is the leading sign; all other coordinates are
normalized by it. This is a genuine bijection of finite sample spaces. -/
def fullSignWordEquiv (N : ℕ) : (Fin (N+1) → Bool) ≃ Bool × (Fin N → Bool) where
  toFun w := (w (Fin.last N),fun i => w i.castSucc^^w (Fin.last N))
  invFun v := Fin.snoc (fun i => v.2 i^^v.1) v.1
  left_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [xor_twice]
  right_inv v := by
    rcases v with ⟨s,w⟩
    apply Prod.ext
    · simp
    · funext i
      simp [xor_twice]

theorem fullSignPolynomial_normalized {N : ℕ} (s : Bool) (w : Fin N → Bool) :
    fullSignPolynomial (Fin.snoc (fun i => w i^^s) s)=C (sign s)*signPolynomial w := by
  ext i
  rw [coeff_C_mul]
  by_cases hi : i<N
  · rw [fullSignPolynomial,ofFn_coeff_eq_val_of_lt _ (by omega),signPolynomial_coeff_low _ _ hi]
    have he : (⟨i,by omega⟩ : Fin (N+1))=(⟨i,hi⟩ : Fin N).castSucc := by apply Fin.ext; rfl
    rw [he,Fin.snoc_castSucc]
    generalize w ⟨i,hi⟩=b
    cases b <;> cases s <;> decide
  · rw [signPolynomial_coeff_high _ _ (by omega)]
    by_cases he : i=N
    · subst i
      rw [fullSignPolynomial,ofFn_coeff_eq_val_of_lt _ (by omega)]
      rw [if_pos rfl]
      change sign ((Fin.snoc (fun i => w i^^s) s : Fin (N+1) → Bool) (Fin.last N))=sign s*1
      rw [Fin.snoc_last,mul_one]
    · rw [fullSignPolynomial,ofFn_coeff_eq_zero_of_ge _ (by omega)]
      simp [he]

/-- Every property invariant under multiplying by a sign has the same
probability in the all-sign and monic-sign models. -/
theorem uniformProbability_fullSign_eq (N : ℕ) (E : ℤ[X] → Prop)
    (hE : ∀ s P,E (C (sign s)*P)↔E P) :
    uniformProbability (fun w : Fin (N+1) → Bool => E (fullSignPolynomial w))=signProbability N E := by
  calc
    _ = uniformProbability (fun v : Bool × (Fin N → Bool) =>
        E (fullSignPolynomial (Fin.snoc (fun i => v.2 i^^v.1) v.1))) :=
      (uniformProbability_equiv (fullSignWordEquiv N).symm (fun w => E (fullSignPolynomial w))).symm
    _ = uniformProbability (fun v : Bool × (Fin N → Bool) => E (signPolynomial v.2)) := by
      simp_rw [fullSignPolynomial_normalized,hE]
    _ = uniformAverage (fun _s : Bool => signProbability N E) :=
      uniformProbability_product_eq_average (fun (_s : Bool) (w : Fin N → Bool) => E (signPolynomial w))
    _ = _ := uniformAverage_const _

theorem sign_scalar_divisibility (f P : ℤ[X]) (s : Bool) :
    f ∣ C (sign s)*P ↔ f ∣ P := by
  cases s <;> simp [sign]

theorem uniformProbability_fullSign_divisor (N : ℕ) (f : ℤ[X]) :
    uniformProbability (fun w : Fin (N+1) → Bool => f ∣ fullSignPolynomial w)=
      signProbability N (fun p => f ∣ p) :=
  uniformProbability_fullSign_eq N _ (fun s P => sign_scalar_divisibility f P s)

#print axioms uniformProbability_fullSign_divisor
end AiMath.Littlewood
