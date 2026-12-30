module

public import Proofs

@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter
variable {d : ℕ}

/-- Theorem 1.1. No monotonicity or distinctness assumption on the list. -/
theorem power_order {m : ℕ} {a : ℕ → ℕ} (hm : 0 < m) (pos : ∀ j < m, 0 < a j) :
    ObstructionFree a m ↔ Unbounded a m := by
  exact order_iff hm pos

/-- Theorem 1.1, eventual equality with fixed gaps and arbitrary residue.
The parametrizing polynomial can additionally be taken monic. -/
theorem eventual_power_gaps {m q : ℕ} {a : ℕ → ℕ} (r B : ℕ) (hq : 0 < q)
    (hm : 0 < m) (pos : ∀ j < m, 0 < a j) (ob : ObstructionFree a m) :
    ∃ (P : ℤ[X]) (g : ℕ → ℕ), P.Monic ∧ 0 < P.natDegree ∧ Pos P ∧
      (∀ j, 0 < j → j < m → B < g j) ∧ ∀ᶠ t : ℕ in atTop,
        2 ≤ input P t ∧ input P t ≡ r [MOD q] ∧
        ∀ j, 0 < j → j < m → length (input P t ^ a j) = joint a j (input P t) + g j := by
  exact prescribed r B hq hm pos ob

/-- Theorem 4.1. Divisibility is required on every nonconstant coefficient. -/
theorem exponent_semigroup {S : Set ℕ} (num : Numerical S) {q : ℕ} (hq : 0 < q) :
    ∃ W : ℤ[X], W.coeff 0 = 1 ∧ 0 < W.natDegree ∧ 0 < W.leadingCoeff ∧
      (∀ i > 0, (q:ℤ) ∣ W.coeff i) ∧ expSet W = S := by
  exact realize num hq

/-- Monic strengthening where there is no modulus on the coefficients. -/
theorem monic_exponent_semigroup {S : Set ℕ} (num : Numerical S) :
    ∃ P : ℤ[X], P.Monic ∧ P.coeff 0 = 1 ∧ 0 < P.coeff 1 ∧ 0 < P.natDegree ∧ expSet P = S := by
  exact monic_semigroup num

/-- Corollary 5.1, equivalence only. No lower rate is asserted. -/
theorem joint_power_comparison {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) :
    (∃ B, ∀ n : ℕ, 0 < n → length (n^b) ≤ joint a m n+B) ↔ b ∈ Generated a m := by
  exact compare_all hb

/-- Corollary 5.1. Every missing exponent gives a quantitative excess.
The ratio uses binary logarithms throughout. -/
theorem joint_power_rate {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) (bad : b ∉ Generated a m) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ x ∧
      (joint a m n:ℝ) + (Cost.log3 x / Real.logb 2 (Cost.log3 x)) / 16384 ≤ length (n^b) := by
  exact rate_of_witness (A:=joint a m) (B:=fun n => length (n^b)) (power_witness hb bad)

/-- An explicit inverse form of the rate in Corollary 5.1. -/
theorem joint_power_cutoff {m b : ℕ} {a : ℕ → ℕ} (hb : 0 < b) (bad : b ∉ Generated a m) :
    ∀ᶠ B : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ n ≤ tower ((4096*B)^(4096*B)) ∧
      joint a m n + B < length (n^b) := by
  exact power_witness hb bad

/-- Finite test bound underlying Corollary 5.1. At most the stated number
of sufficiently large heights can be cheap for a nonpositive monic input. -/
theorem monic_test_count {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree) (neg : ¬ Pos p)
    (C : ℕ) (S : Finset ℕ)
    (big : ∀ t ∈ S, 2 * (∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).natAbs) + 4 ≤ t)
    (short : ∀ t ∈ S, length (input p t) ≤ t+C) :
    S.card ≤ (64*(C+2))^(12*(64*(C+2))) := by
  by_contra! h
  obtain ⟨t,ht,c⟩ := Cost.quantitative_reject hp hd neg C S big
    ((Cost.limit_bound (C:=C) le_rfl).trans_lt h)
  exact c.not_ge (short t ht)

/-- Proposition 2.2, joint stabilization for monic positive-degree polynomials. -/
theorem family_stabilization {m : ℕ} {P : ℕ → ℤ[X]} (hm : 0 < m) (ok : ∀ j < m, Nice (P j)) :
    ∃ B, ∀ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m = t+B := by
  exact stabilize_family hm ok

/-- Section 5, several bases. -/
theorem vector_order {m : ℕ} {a : ℕ → Fin d → ℕ} (hm : 0 < m) (pos : ∀ i < m, a i ≠ 0) :
    Independent a m ↔ ∀ B, ∃ x, (∀ i, 0 < x i) ∧ vectorGap a m x B := by
  exact vector_iff hm pos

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
  exact several hm pos ind B hq r


/-- Section 5. All finite sublists, including the empty list and repetitions. -/
theorem poset_orders {α : Type*} [Fintype α] [PartialOrder α] :
    ∃ a : α → ℕ, Function.Injective a ∧ (∀ x, 0 < a x) ∧
      ∀ m : ℕ, ∀ z : ℕ → α, Unbounded (a ∘ z) m ↔
        ∀ j < m, ∀ i < j, ¬ z j ≤ z i := by
  exact poset

/-- Theorem 6.2. Qualitative variant for integral polynomials.
The interval width is fixed and its minimum saving tends to infinity. -/
theorem joint_intervals (F : Finset ℤ[X]) (deg : ∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff)
    (w : ℕ) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 4 ∧
      ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, t ≤ input P t ∧
        ∃ b l, Chain b l ∧ ∀ r ≤ w, l+B < length (input P t+r) ∧
          ∀ f ∈ F, ∃ i ≤ l, (b i : ℤ) = f.eval (input P t+r : ℤ) := by
  exact intervals F deg w


/-- Theorem 6.2 with arbitrary width, saving and lower bound on the start.
The height of the construction is unrestricted. A single chain works for
the entire interval. Only positive integral outputs are required. -/
theorem universal_intervals (w B N : ℕ → ℕ) :
    ∃ n : ℕ → ℕ, (∀ t, N t ≤ n t) ∧ ∀ F : Finset ℚ[X],
      (∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff) →
      ∀ᶠ t : ℕ in atTop, ∃ b l, Chain b l ∧ ∀ r ≤ w t, l+B t < length (n t+r) ∧
        ∀ f ∈ F, ∀ m : ℕ, 0 < m → f.eval ((n t+r:ℕ):ℚ) = m → Holds b l m := by
  obtain ⟨n,hn,h⟩ := diagonal_intervals w B N
  refine ⟨n,hn,fun F hF => ?_⟩
  filter_upwards [h F hF] with t ht
  obtain ⟨b,l,hb,c⟩ := ht
  exact ⟨b,l,hb,fun r hr => ⟨(c r hr).1,fun f hf m _ => (c r hr).2 f hf m⟩⟩

/-- Theorem 6.2 with η = γ = 1 and the full interval as the subinterval.
The parameter t indexes the intervals and need not equal a tower height. -/
theorem logarithmic_intervals :
    ∃ n : ℕ → ℕ, (∀ t, t+1 ≤ n t) ∧ ∀ F : Finset ℚ[X],
      (∀ f ∈ F, 2 ≤ f.natDegree ∧ 0 < f.leadingCoeff) →
      ∀ᶠ t : ℕ in atTop, ∃ b l, Chain b l ∧
        Real.logb 2 t / Real.logb 2 (Real.logb 2 t) ≤ (t:ℝ) ∧
        ∀ r ≤ t, (l:ℝ) + Real.logb 2 t / Real.logb 2 (Real.logb 2 t) ≤ length (n t+r) ∧
          ∀ f ∈ F, ∀ m : ℕ, 0 < m → f.eval ((n t+r:ℕ):ℚ) = m → Holds b l m := by
  obtain ⟨n,hn,h⟩ := universal_intervals id id (fun t => t+1)
  refine ⟨n,hn,fun F hF => ?_⟩
  filter_upwards [h F hF,eventually_ge_atTop 4] with t ht ht'
  obtain ⟨b,l,hb,c⟩ := ht
  refine ⟨b,l,hb,log_ratio_le ht',fun r hr => ⟨?_,(c r hr).2⟩⟩
  exact (add_le_add_right (log_ratio_le ht') _).trans
    (by exact_mod_cast (show l+t ≤ length (n t+r) from (c r hr).1.le))

/-- Both comparisons of Theorem 6.1 for monic integral polynomials.
The domain is the positive arguments for which the value is positive. -/
theorem monic_comparison {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    ((∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) →
      length (f.eval (n:ℤ)).toNat ≤ length n+B) ↔ Pos f) ∧
    ((∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) →
      length n ≤ length (f.eval (n:ℤ)).toNat+B) ↔ ∃ c : ℕ, f = X - C (c:ℤ)) := by
  exact ⟨forwards hm hd, backwards hm hd⟩

/-- Theorem 1.2. Primitive refers to the coefficients of positive degree. -/
theorem polynomial_comparison {F G : ℤ[X]} (hf : Growth F) (hg : Growth G) :
    (Cheaper F G → ∃ H : ℚ[X], ratPoly F = H.comp (ratPoly G)) ∧
    (PrimitivePart G → Cheaper F G → ∃ H : ℤ[X], F = H.comp G) ∧
    (PrimitivePart G → Pos G → G.coeff 0 = 0 →
      (Cheaper F G ↔ ∃ H : ℤ[X], Pos H ∧ F = H.comp G)) := by
  exact compare_polys hf hg

/-- Theorem 6.1 for arbitrary rational functions. Both equivalences, without rates. -/
theorem rational_function_comparison {A B : ℚ[X]} (many : ManyValues A B) (nc : ¬∃ c : ℚ, A = B*C c) :
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length m ≤ length n+K) ↔ ∃ U : ℤ[X], Pos U ∧ A = B*ratPoly U) ∧
    ((∃ K : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → Value A B n m →
        length n ≤ length m+K) ↔ ∃ a c : ℕ, 0 < a ∧ C (a:ℚ)*A = B*(X-C (c:ℚ))) := by
  exact rational_criteria many nc

end PolyPowers
