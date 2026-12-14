module

public import AiMath.LittlewoodManyEvenLifts
public import AiMath.LittlewoodNorm
public import AiMath.LittlewoodWindowNorm

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The raw companion has exactly the same coefficient-window norm as the
product. Ambient reversal makes this valid even if cancellation lowers degree. -/
theorem raw_factor_squareWindow (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e) :
    squareWindow (A*reflect e B) (d+e)=squareWindow (A*B) (d+e) := by
  have hr : (reflect e B).natDegree ≤ e := natDegree_reflect_le.trans (max_le (le_refl e) hB)
  apply reciprocal_identity_squareWindow
  rw [reflect_mul _ _ hA hr,reflect_mul _ _ hA hB,reflect_reflect]
  ring

theorem int_mod_four_two_iff (z : ℤ) : z%4=2 ↔ (z:ZMod 4)=2 := by
  simpa using (ZMod.intCast_eq_intCast_iff' z 2 4).symm

theorem int_mod_two_zero_iff (z : ℤ) : z%2=0 ↔ (z:ZMod 2)=0 := by
  simpa using (ZMod.intCast_eq_intCast_iff' z 0 2).symm

/-- The norm budget for every actual integer factorization above a pair of
lifts, with no restriction on the coefficients of its factors or companion. -/
theorem integer_factor_lift_norm_budget {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (v : Fin (d+e) → Bool) (hAB : A*B=signPolynomial v) :
    4*companionTwoCount a U b V ≤ companionEvenCount a b := by
  let R := A*reflect e B
  have hnorm : squareWindow R (d+e)=(d+e+1:ℤ) := by
    rw [show R=A*reflect e B from rfl,raw_factor_squareWindow A B d e hA hB,hAB]
    exact signPolynomial_squareWindow v
  have hmap : rawLiftCompanion a U b V=R.map (Int.castRingHom (ZMod 4)) := by
    dsimp [R]
    rw [rawLiftCompanion,ha,hb,reflect_map,← Polynomial.map_mul]
  have hcoeff (j : ℕ) : (rawLiftCompanion a U b V).coeff j=(R.coeff j:ZMod 4) := by
    simpa using congrArg (fun p : (ZMod 4)[X] => p.coeff j) hmap
  have hpar (j : ℕ) : (R.coeff j:ZMod 2)=(rawCompanionParity a b).coeff j := by
    have h := rawLiftCompanion_coeff_reduction a U b V j
    rw [hcoeff] at h
    simpa only [map_intCast] using h
  have htwo (j : ℕ) : R.coeff j%4=2 ↔ (rawLiftCompanion a U b V).coeff j=2 := by
    rw [int_mod_four_two_iff,← hcoeff]
  have heven (j : ℕ) : R.coeff j%2=0 ↔ (rawCompanionParity a b).coeff j=0 := by
    rw [int_mod_two_zero_iff,hpar]
  have hcard2 : (Finset.univ.filter (fun i : Fin (d+e+1) => R.coeff i.val%4=2)).card=
      companionTwoCount a U b V := by
    unfold companionTwoCount
    calc
      _ = (Finset.univ.filter (fun i : Fin (d+e+1) => (rawLiftCompanion a U b V).coeff i.val=2)).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,htwo]
      _ = _ := fin_window_filter_card (d+e) (fun j => (rawLiftCompanion a U b V).coeff j=2)
  have hcardE : (Finset.univ.filter (fun i : Fin (d+e+1) => R.coeff i.val%2=0)).card=
      companionEvenCount a b := by
    unfold companionEvenCount
    calc
      _ = (Finset.univ.filter (fun i : Fin (d+e+1) => (rawCompanionParity a b).coeff i.val=0)).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,heven]
      _ = _ := fin_window_filter_card (d+e) (fun j => (rawCompanionParity a b).coeff j=0)
  have hnormFin : (∑ i : Fin (d+e+1), R.coeff i.val*R.coeff i.val) =
      (Fintype.card (Fin (d+e+1)):ℤ) := by
    calc
      _ = squareWindow R (d+e) := by
        rw [← Finset.sum_range (fun j => R.coeff j*R.coeff j)]
        simp only [squareWindow,pow_two]
      _ = (d+e+1:ℤ) := hnorm
      _ = _ := by simp
  have hbudget := even_coefficient_budget (fun i : Fin (d+e+1) => R.coeff i.val) hnormFin
  rw [hcard2,hcardE] at hbudget
  exact_mod_cast hbudget

/-- Actual sign factorizations above the prescribed modulo-four lifts. All
factor coefficients are arbitrary integers; monicity and degrees match the
manuscript's factor family. -/
def HasSignFactorizationAbove {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A.natDegree=d ∧ B.natDegree=e ∧
    liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)) ∧
    liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)) ∧
    ∃ v : Fin (d+e) → Bool, A*B=signPolynomial v

/-- The full many-even-coefficients branch, derived from actual integer
factorizations. The endpoint assumptions are proved from J=a b, not supplied
as restrictions on the realizable lift pairs. -/
theorem sign_factorization_many_even_probability {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (hd : 0<d) (he : 0<e)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e)) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      HasSignFactorizationAbove a w.1 b w.2) ≤ Real.exp (-(companionEvenCount a b:ℝ)/32) := by
  obtain ⟨ha,hb⟩ := binary_factor_constants_true a b hd he hab
  apply le_trans (uniformProbability_mono (fun w hw => ?_))
    (many_even_lift_probability a b hd he ha hb)
  obtain ⟨A,B,_hA,_hB,hAd,hBe,hmA,hmB,v,hAB⟩ := hw
  exact integer_factor_lift_norm_budget a w.1 b w.2 A B hAd.le hBe.le hmA hmB v hAB

theorem sign_factorization_probability_of_many_even {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (hd : 0<d) (he : 0<e)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e))
    (δ : ℝ) (hE : δ*((d+e:ℕ):ℝ) ≤ companionEvenCount a b) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      HasSignFactorizationAbove a w.1 b w.2) ≤ Real.exp (-δ*((d+e:ℕ):ℝ)/32) := by
  apply (sign_factorization_many_even_probability a b hd he hab).trans
  apply Real.exp_le_exp.mpr
  linarith

#print axioms integer_factor_lift_norm_budget
#print axioms sign_factorization_many_even_probability
end AiMath.Littlewood
