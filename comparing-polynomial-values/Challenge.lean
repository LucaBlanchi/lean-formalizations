module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.DerivedSet

/-! Chain indices begin at zero, including the initial register 1.
Only the first m terms of a list represented as a function ℕ → α are used.
The size of a chain excludes the initial register. -/
@[expose] public noncomputable section
namespace AMC

def Chain (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    a (i+1) = a j + a k ∨ a (i+1) = a j * a k

def Holds (b : ℕ → ℕ) (l n : ℕ) : Prop := ∃ i ≤ l, b i = n

def Reaches (n r : ℕ) : Prop := ∃ a : ℕ → ℕ, Chain a r ∧ a r = n

def length (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches n r then Nat.find h else 0

def tower (t : ℕ) : ℕ := 2^(2^t)

open Polynomial

def input (p : ℤ[X]) (t : ℕ) : ℕ := (p.eval (tower t : ℤ)).toNat

def Cost.log3 (x : ℝ) := Real.logb 2 (Real.logb 2 (Real.logb 2 x))

end AMC

namespace PolyPowers
open AMC Polynomial Filter

def Pos (P : ℤ[X]) := ∀ i, 0 ≤ P.coeff i

def expSet (P : ℤ[X]) := {e : ℕ | Pos (P ^ e)}

def Numerical (S : Set ℕ) := 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
  ∃ c : ℕ, 0 < c ∧ ∀ k, c ≤ k → k ∈ S

def Nice (W : ℤ[X]) := W.Monic ∧ 0 < W.natDegree ∧ Pos W

def Builds (u : ℕ → ℕ) (m r : ℕ) := ∃ b, Chain b r ∧ ∀ j < m, Holds b r (u j)

def familyCost (u : ℕ → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Builds u m r then Nat.find h else 0

def Generated (a : ℕ → ℕ) (j : ℕ) := AddSubmonoid.closure (a '' Set.Iio j)

def ObstructionFree (a : ℕ → ℕ) (m : ℕ) :=
  ∀ j, 0 < j → j < m → a j ∉ Generated a j

def Emits (a : ℕ → ℕ) (m n r : ℕ) :=
  ∃ b, Chain b r ∧ ∀ j < m, Holds b r (n^a j)

def joint (a : ℕ → ℕ) (m n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Emits a m n r then Nat.find h else 0

def Unbounded (a : ℕ → ℕ) (m : ℕ) := ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
  ∀ j, 0 < j → j < m → joint a j n + B < length (n^a j)

variable {d : ℕ}

def Independent (a : ℕ → Fin d → ℕ) (m : ℕ) :=
  ∀ j, 0 < j → j < m → a j ∉ AddSubmonoid.closure (a '' Set.Iio j)

def output (x v : Fin d → ℕ) := ∏ i, x i ^ v i

def VectorEmits (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) (r : ℕ) :=
  ∃ b, Chain b r ∧ ∀ j < m, Holds b r (output x (a j))

def jointVector (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) : ℕ := by
  classical
  exact if h : ∃ r, VectorEmits a m x r then Nat.find h else 0

def vectorGap (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) (B : ℕ) :=
  ∀ j, 0 < j → j < m → jointVector a j x + B < length (output x (a j))

def Growth (p : ℤ[X]) := 0 < p.natDegree ∧ 0 < p.leadingCoeff
def Cheaper (f g : ℤ[X]) := ∃ B, ∀ᶠ n : ℕ in atTop,
  length (f.eval (n:ℤ)).toNat ≤ length (g.eval (n:ℤ)).toNat + B

def PrimitivePart (G : ℤ[X]) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ j : ℕ, 0 < j ∧ ¬(p:ℤ) ∣ G.coeff j

abbrev ratPoly (G : ℤ[X]) : ℚ[X] := G.map (Int.castRingHom ℚ)

def Value (A B : ℚ[X]) (n m : ℕ) :=
  B.eval (n:ℚ) ≠ 0 ∧ A.eval (n:ℚ) = B.eval (n:ℚ)*m

def ManyValues (A B : ℚ[X]) :=
  ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Value A B n m

/-- Theorem 1.1. No monotonicity or distinctness assumption on the list. -/
theorem power_order {m : ℕ} {a : ℕ → ℕ} (hm : 0 < m) (pos : ∀ j < m, 0 < a j) :
    ObstructionFree a m ↔ Unbounded a m := by
  sorry

/-- Theorem 1.1, eventual equality with fixed gaps and arbitrary residue.
The parametrizing polynomial can additionally be taken monic. -/
theorem eventual_power_gaps {m q : ℕ} {a : ℕ → ℕ} (r B : ℕ) (hq : 0 < q)
    (hm : 0 < m) (pos : ∀ j < m, 0 < a j) (ob : ObstructionFree a m) :
    ∃ (P : ℤ[X]) (g : ℕ → ℕ), P.Monic ∧ 0 < P.natDegree ∧ Pos P ∧
      (∀ j, 0 < j → j < m → B < g j) ∧ ∀ᶠ t : ℕ in atTop,
        2 ≤ input P t ∧ input P t ≡ r [MOD q] ∧
        ∀ j, 0 < j → j < m → length (input P t ^ a j) = joint a j (input P t) + g j := by
  sorry

/-- Theorem 4.1. Divisibility is required on every nonconstant coefficient. -/
theorem exponent_semigroup {S : Set ℕ} (num : Numerical S) {q : ℕ} (hq : 0 < q) :
    ∃ W : ℤ[X], W.coeff 0 = 1 ∧ 0 < W.natDegree ∧ 0 < W.leadingCoeff ∧
      (∀ i > 0, (q:ℤ) ∣ W.coeff i) ∧ expSet W = S := by
  sorry

/-- Monic strengthening where there is no modulus on the coefficients. -/
theorem monic_exponent_semigroup {S : Set ℕ} (num : Numerical S) :
    ∃ P : ℤ[X], P.Monic ∧ P.coeff 0 = 1 ∧ 0 < P.coeff 1 ∧ 0 < P.natDegree ∧ expSet P = S := by
  sorry

/-- Corollary 5.1, equivalence only. No lower rate is asserted. -/
theorem joint_power_comparison {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) :
    (∃ B, ∀ n : ℕ, 0 < n → length (n^b) ≤ joint a m n+B) ↔ b ∈ Generated a m := by
  sorry

/-- Corollary 5.1. Every missing exponent gives a quantitative excess.
The ratio uses binary logarithms throughout. -/
theorem joint_power_rate {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) (bad : b ∉ Generated a m) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ x ∧
      (joint a m n:ℝ) + (Cost.log3 x / Real.logb 2 (Cost.log3 x)) / 16384 ≤ length (n^b) := by
  sorry

/-- An explicit inverse form of the rate in Corollary 5.1. -/
theorem joint_power_cutoff {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) (bad : b ∉ Generated a m) :
    ∀ᶠ B : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ n ≤ tower ((4096*B)^(4096*B)) ∧
      joint a m n + B < length (n^b) := by
  sorry

/-- Finite test bound underlying Corollary 5.1. At most the stated number
of sufficiently large heights can be cheap for a nonpositive monic input. -/
theorem monic_test_count {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree) (neg : ¬ Pos p)
    (C : ℕ) (S : Finset ℕ)
    (big : ∀ t ∈ S, 2 * (∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).natAbs) + 4 ≤ t)
    (short : ∀ t ∈ S, length (input p t) ≤ t+C) :
    S.card ≤ (64*(C+2))^(12*(64*(C+2))) := by
  sorry

/-- Proposition 2.2, joint stabilization for monic positive-degree polynomials. -/
theorem family_stabilization {m : ℕ} {P : ℕ → ℤ[X]} (hm : 0 < m) (ok : ∀ j < m, Nice (P j)) :
    ∃ B, ∀ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m = t+B := by
  sorry

/-- Section 5, several bases. -/
theorem vector_order {m : ℕ} {a : ℕ → Fin d → ℕ} (hm : 0 < m) (pos : ∀ i < m, a i ≠ 0) :
    Independent a m ↔ ∀ B, ∃ x, (∀ i, 0 < x i) ∧ vectorGap a m x B := by
  sorry

/-- Section 5 with independently prescribed residue classes, strengthened
to exact eventual gaps on a common monic parametrization. -/
theorem eventual_vector_gaps {m q : ℕ} {a : ℕ → Fin d → ℕ}
    (hm : 0 < m) (pos : ∀ i < m, a i ≠ 0) (ind : Independent a m)
    (B : ℕ) (hq : 0 < q) (r : Fin d → ℕ) :
    ∃ (U : Fin d → ℤ[X]) (g : ℕ → ℕ), (∀ i, Nice (U i)) ∧
      (∀ j, 0 < j → j < m → B < g j) ∧
      ∀ᶠ t : ℕ in atTop, (∀ i, tower t ≤ input (U i) t ∧ input (U i) t ≡ r i [MOD q]) ∧
        ∀ j, 0 < j → j < m → length (output (fun i => input (U i) t) (a j)) =
          jointVector a j (fun i => input (U i) t) + g j := by
  sorry


/-- Section 5. All finite sublists, including the empty list and repetitions. -/
theorem poset_orders {α : Type*} [Fintype α] [PartialOrder α] :
    ∃ a : α → ℕ, Function.Injective a ∧ (∀ x, 0 < a x) ∧
      ∀ m : ℕ, ∀ z : ℕ → α, Unbounded (a ∘ z) m ↔
        ∀ j < m, ∀ i < j, ¬ z j ≤ z i := by
  sorry

/-- Theorem 6.2. Qualitative variant for integral polynomials.
The interval width is fixed and its minimum saving tends to infinity. -/
theorem joint_intervals (F : Finset ℤ[X]) (deg : ∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff)
    (w : ℕ) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 4 ∧
      ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, t ≤ input P t ∧
        ∃ b l, Chain b l ∧ ∀ r ≤ w, l+B < length (input P t+r) ∧
          ∀ f ∈ F, ∃ i ≤ l, (b i : ℤ) = f.eval (input P t+r : ℤ) := by
  sorry


/-- Theorem 6.2 with arbitrary width, saving and lower bound on the start.
The height of the construction is unrestricted. A single chain works for
the entire interval. Only positive integral outputs are required. -/
theorem universal_intervals (w B N : ℕ → ℕ) :
    ∃ n : ℕ → ℕ, (∀ t, N t ≤ n t) ∧ ∀ F : Finset ℚ[X],
      (∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff) →
      ∀ᶠ t : ℕ in atTop, ∃ b l, Chain b l ∧ ∀ r ≤ w t, l+B t < length (n t+r) ∧
        ∀ f ∈ F, ∀ m : ℕ, 0 < m → f.eval ((n t+r:ℕ):ℚ) = m → Holds b l m := by
  sorry

/-- Theorem 6.2 with η = γ = 1 and the full interval as the subinterval.
The parameter t indexes the intervals and need not equal a tower height. -/
theorem logarithmic_intervals :
    ∃ n : ℕ → ℕ, (∀ t, t+1 ≤ n t) ∧ ∀ F : Finset ℚ[X],
      (∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff) →
      ∀ᶠ t : ℕ in atTop, ∃ b l, Chain b l ∧
        Real.logb 2 t / Real.logb 2 (Real.logb 2 t) ≤ (t:ℝ) ∧
        ∀ r ≤ t, (l:ℝ) + Real.logb 2 t / Real.logb 2 (Real.logb 2 t) ≤ length (n t+r) ∧
          ∀ f ∈ F, ∀ m : ℕ, 0 < m → f.eval ((n t+r:ℕ):ℚ) = m → Holds b l m := by
  sorry

/-- Both comparisons of Theorem 6.1 for monic integral polynomials.
The domain is the positive arguments for which the value is positive. -/
theorem monic_comparison {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    ((∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) →
      length (f.eval (n:ℤ)).toNat ≤ length n+B) ↔ Pos f) ∧
    ((∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) →
      length n ≤ length (f.eval (n:ℤ)).toNat+B) ↔ ∃ c : ℕ, f = X - C (c:ℤ)) := by
  sorry

/-- Theorem 1.2. Primitive refers to the coefficients of positive degree. -/
theorem polynomial_comparison {F G : ℤ[X]} (hf : Growth F) (hg : Growth G) :
    (Cheaper F G → ∃ H : ℚ[X], ratPoly F = H.comp (ratPoly G)) ∧
    (PrimitivePart G → Cheaper F G → ∃ H : ℤ[X], F = H.comp G) ∧
    (PrimitivePart G → Pos G → G.coeff 0 = 0 →
      (Cheaper F G ↔ ∃ H : ℤ[X], Pos H ∧ F = H.comp G)) := by
  sorry

/-- Theorem 6.1 for arbitrary rational functions. Both equivalences, without rates. -/
theorem rational_function_comparison {A B : ℚ[X]} (many : ManyValues A B) (nc : ¬∃ c : ℚ, A = B*C c) :
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length m ≤ length n+K) ↔ ∃ U : ℤ[X], Pos U ∧ A = B*ratPoly U) ∧
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length n ≤ length m+K) ↔ ∃ a c : ℕ, 0 < a ∧ C (a:ℚ)*A = B*(X-C (c:ℚ))) := by
  sorry

end PolyPowers
