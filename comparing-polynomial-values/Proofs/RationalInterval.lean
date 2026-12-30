module

public import Proofs.Interval
public import Proofs.Progression
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Ring

/-! Clearing denominators on all occupied residue classes of a finite family.
Only those classes attaining an integral value need to produce an output. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

lemma family_denominator (F : Finset ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ f ∈ F, ∃ P : ℤ[X], ratPoly P = C (D:ℚ)*f := by
  choose d hd g hg using common_denom
  refine ⟨∏ f ∈ F, d f,prod_pos (fun i _ => hd i),fun f hf => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem d hf
  refine ⟨C (k:ℤ)*g f,?_⟩
  rw [ratPoly,Polynomial.map_mul,map_C]
  change C (↑(k:ℤ):ℚ)*ratPoly (g f) = _
  rw [hg,hk,Nat.cast_mul,map_mul,Int.cast_natCast]
  ring

lemma progression_family (F : Finset ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∃ G : ℕ → ℚ[X] → ℤ[X], ∀ r f,
      2 ≤ (G r f).natDegree ∧ 0 < (G r f).leadingCoeff ∧
      (f ∈ F → 2 ≤ f.natDegree → 0 < f.leadingCoeff →
        ∀ x m : ℕ, f.eval ((D*x+r:ℕ):ℚ) = m → (G r f).eval (x:ℤ) = m) := by
  classical
  obtain ⟨D,hD,hf⟩ := family_denominator F
  suffices hh : ∀ r : ℕ, ∀ f : ℚ[X], ∃ G : ℤ[X],
      2 ≤ G.natDegree ∧ 0 < G.leadingCoeff ∧
      (f ∈ F → 2 ≤ f.natDegree → 0 < f.leadingCoeff →
        ∀ x m : ℕ, f.eval ((D*x+r:ℕ):ℚ) = m → G.eval (x:ℤ) = m) by
    choose G hG using hh
    exact ⟨D,hD,G,hG⟩
  intro r f
  by_cases e : f ∈ F ∧ 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff ∧
      ∃ s b : ℕ, f.eval ((D*s+r:ℕ):ℚ) = b
  · obtain ⟨mem,deg,lc,s,b,ev⟩ := e
    obtain ⟨P,hP⟩ := hf f mem
    obtain ⟨H,gH,dH,_,eq⟩ := progression (by omega) lc ev hD hP
    refine ⟨H.comp (X-C (s:ℤ)),?_,?_,fun _ _ _ x m hm => ?_⟩
    · rw [natDegree_comp,natDegree_sub_C,natDegree_X,mul_one,dH]
      exact deg
    · rw [leadingCoeff_comp (by rw [natDegree_sub_C,natDegree_X];decide :
        (X-C (s:ℤ)).natDegree ≠ 0),(monic_X_sub_C _).leadingCoeff,one_pow,mul_one]
      exact gH.2
    have ep := congrArg (Polynomial.eval (↑((x:ℤ)-s):ℚ)) eq
    rw [eval_comp,ratPoly,ratPoly] at ep
    have ez (p : ℤ[X]) : (p.map (Int.castRingHom ℚ)).eval (↑((x:ℤ)-s):ℚ) =
        (↑(p.eval ((x:ℤ)-s)):ℚ) := eval_map_apply (Int.castRingHom ℚ) _
    rw [ez,ez,line,eval_add,eval_mul,eval_C,eval_X,eval_C] at ep
    rw [show (↑((D:ℤ)*((x:ℤ)-s)+↑(D*s+r:ℕ)):ℚ) = ↑(D*x+r:ℕ) by push_cast;ring,hm] at ep
    rw [eval_comp,eval_sub,eval_X,eval_C]
    exact_mod_cast ep.symm
  exact ⟨X^2,by simp,by simp,fun a b c x m h => (e ⟨a,b,c,x,m,h⟩).elim⟩

lemma countable_polynomials : Countable ℚ[X] := by
  apply Function.Injective.countable (f:=fun f : ℚ[X] => f.toFinsupp.coeff)
  exact fun _ _ h => toFinsupp_injective (by ext i;exact DFunLike.congr_fun h i)

end PolyPowers
