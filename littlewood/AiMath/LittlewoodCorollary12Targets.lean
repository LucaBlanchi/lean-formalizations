module

public import AiMath.LittlewoodSignProbability
public import OdlyzkoPoonen.Polynomial.RationalReducibility
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The two displayed terms in Corollary 1.2. N=n+1 counts coefficients;
`signProbability n` still samples a polynomial of degree n. -/
noncomputable def corollary12MainTerm (n : ℕ) : ℝ :=
  (if 2 ∣ n+1 then 2*Real.sqrt (2/(Real.pi*((n+1:ℕ):ℝ))) else 0)+
    (if 3 ∣ n+1 then 4*Real.sqrt 3/(Real.pi*((n+1:ℕ):ℝ)) else 0)

/-- Exact full-sequence expansion target. A definition is not a proof. -/
def Corollary12Expansion : Prop :=
  (fun n : ℕ => signProbability n ReducibleOverRat-corollary12MainTerm n)=O[atTop]
    (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2))

/-- The strengthened error is along degrees for which the coefficient count
is odd, not along odd polynomial degrees. -/
def Corollary12OddExpansion : Prop :=
  (fun n : ℕ => signProbability n ReducibleOverRat-corollary12MainTerm n)
    =O[atTop ⊓ Filter.principal {n : ℕ | Odd (n+1)}]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ)))

noncomputable def corollary12LeastPrimeTerm (ell n : ℕ) : ℝ :=
  (2/Real.sqrt (ell:ℝ))*(2*(ell:ℝ)/(Real.pi*((n+1:ℕ):ℝ)))^(((ell-1:ℕ):ℝ)/2)

/-- The fixed odd least-prime-divisor asymptotic. The prime is fixed before
the degree tends to infinity along the stated arithmetic subsequence. -/
def Corollary12LeastPrimeExpansion : Prop :=
  ∀ ell : ℕ, ell.Prime → Odd ell →
    Asymptotics.IsEquivalent
      (atTop ⊓ Filter.principal {n : ℕ | Odd (n+1) ∧ Nat.minFac (n+1)=ell})
      (fun n : ℕ => signProbability n ReducibleOverRat)
      (corollary12LeastPrimeTerm ell)

/-- All quantitative conclusions still required for the full corollary. -/
def Corollary12Quantitative : Prop :=
  Corollary12Expansion ∧ Corollary12OddExpansion ∧ Corollary12LeastPrimeExpansion

end AiMath.Littlewood
