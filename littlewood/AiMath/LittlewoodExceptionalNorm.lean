module

public import AiMath.LittlewoodExceptionalSets
public import AiMath.LittlewoodManyEvenIntegral

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- The exceptional-coefficient norm budget on exactly the finite window
used by the probability model. -/
theorem exceptional_window_budget (N : ℕ) (Q : ℤ[X])
    (hnorm : squareWindow Q N=(N+1:ℤ)) :
    8*(coefficientExceptionSet N Q).card ≤
      9*((Finset.range (N+1)).filter (fun j => Q.coeff j%2=0)).card := by
  have hnormFin : (∑ i : Fin (N+1), Q.coeff i.val*Q.coeff i.val) =
      (Fintype.card (Fin (N+1)):ℤ) := by
    calc
      _ = squareWindow Q N := by
        rw [← Finset.sum_range (fun j => Q.coeff j*Q.coeff j)]
        simp only [squareWindow,pow_two]
      _ = (N+1:ℤ) := hnorm
      _ = _ := by simp
  have h := exceptional_coefficient_budget (fun i : Fin (N+1) => Q.coeff i.val) hnormFin
  rw [fin_window_filter_card N (fun j => ¬(Q.coeff j=1 ∨ Q.coeff j= -1)),
    fin_window_filter_card N (fun j => Q.coeff j%2=0)] at h
  exact_mod_cast h

/-- The even coefficient count of every actual raw companion is exactly the
fixed count E from the binary reductions. -/
theorem integral_raw_companion_even_count {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4))) :
    ((Finset.range (d+e+1)).filter (fun j => (A*reflect e B).coeff j%2=0)).card=
      companionEvenCount a b := by
  have hmap : rawLiftCompanion a U b V=(A*reflect e B).map (Int.castRingHom (ZMod 4)) := by
    rw [rawLiftCompanion,ha,hb,reflect_map,← Polynomial.map_mul]
  have hpar (j : ℕ) : ((A*reflect e B).coeff j:ZMod 2)=(rawCompanionParity a b).coeff j := by
    have h := rawLiftCompanion_coeff_reduction a U b V j
    rw [hmap,coeff_map] at h
    simpa using h
  unfold companionEvenCount
  congr 1
  ext j
  simp only [Finset.mem_filter,int_mod_two_zero_iff,hpar]

/-- A common symmetric exception set sufficient for all normalized products
has size at most 9E/4. The weaker constant avoids assuming the manuscript's
single-prescription parametrization already matches the four-array API. -/
theorem integral_symmetric_exception_budget {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.natDegree≤d) (hB : B.natDegree≤e)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (v : Fin (d+e) → Bool) (hAB : A*B=signPolynomial v) :
    4*(symmetricExceptionSet (d+e) (A*reflect e B)).card ≤ 9*companionEvenCount a b := by
  have hn : squareWindow (A*reflect e B) (d+e)=(d+e+1:ℤ) := by
    rw [raw_factor_squareWindow A B d e hA hB,hAB]
    exact signPolynomial_squareWindow v
  have hbudget := exceptional_window_budget (d+e) (A*reflect e B) hn
  rw [integral_raw_companion_even_count a U b V A B ha hb] at hbudget
  have hcard := symmetricExceptionSet_card (d+e) (A*reflect e B)
  omega

#print axioms integral_symmetric_exception_budget
end AiMath.Littlewood
