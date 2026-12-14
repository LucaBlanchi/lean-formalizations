module

public import AiMath.LittlewoodBinaryDivisorAsymptotics

@[expose] public section

set_option maxHeartbeats 1000000

namespace AiMath.Littlewood
open Polynomial Filter
open scoped BigOperators Classical Topology

theorem binaryPolynomial_monic {d : ℕ} (a : Fin d → Bool) : (binaryPolynomial a).Monic := by
  simpa only [binaryPolynomial,add_comm] using
    (monic_X_pow_add (ofFn_degree_lt (fun i : Fin d => (bitInt (a i):ZMod 2))))

theorem binaryPolynomial_natDegree {d : ℕ} (a : Fin d → Bool) :
    (binaryPolynomial a).natDegree = d := by
  unfold binaryPolynomial
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using
      (ofFn_degree_lt (fun i : Fin d => (bitInt (a i):ZMod 2)))

theorem allOnes_monic (N : ℕ) : (allOnes N).Monic := by
  simpa only [allOnes,add_comm] using
    (monic_X_pow_add (ofFn_degree_lt (fun _i : Fin N => (1:ZMod 2))))

theorem allOnes_natDegree (N : ℕ) : (allOnes N).natDegree = N := by
  unfold allOnes
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using (ofFn_degree_lt (fun _i : Fin N => (1:ZMod 2)))

theorem binaryPolynomial_injective (d : ℕ) : Function.Injective (@binaryPolynomial d) := by
  intro a b h
  have hbit : Function.Injective (fun c : Bool => (bitInt c:ZMod 2)) := by decide
  funext i
  apply hbit
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h
  simpa only [binaryPolynomial,coeff_add,ofFn_coeff_eq_val_of_lt _ i.isLt,
    coeff_X_pow,ne_of_lt i.isLt,ite_false,add_zero] using hc

/-- Ordered monic factorizations of a fixed binary polynomial. The second
factor is retained in the data, but uniquely determined by the first. -/
abbrev BinaryFactorization (D : (ZMod 2)[X]) :=
  {p : (ZMod 2)[X] × (ZMod 2)[X] // p.1.Monic ∧ p.2.Monic ∧ p.1*p.2=D}

def binaryFactorFirst (D : (ZMod 2)[X]) (p : BinaryFactorization D) : MonicDivisor D :=
  ⟨p.val.1,p.property.1,⟨p.val.2,p.property.2.2.symm⟩⟩

theorem binaryFactorFirst_injective (D : (ZMod 2)[X]) : Function.Injective (binaryFactorFirst D) := by
  intro p q h
  have hf : p.val.1=q.val.1 := congrArg Subtype.val h
  have hprod := p.property.2.2.trans q.property.2.2.symm
  rw [← hf] at hprod
  have hs : p.val.2=q.val.2 := mul_left_cancel₀ p.property.1.ne_zero hprod
  exact Subtype.ext (Prod.ext hf hs)

@[instance_reducible]
noncomputable def binaryFactorizationFintype (D : (ZMod 2)[X]) (hD : D ≠ 0) :
    Fintype (BinaryFactorization D) := by
  let := Polynomial.fintypeSubtypeMonicDvd D hD
  exact Fintype.ofInjective (binaryFactorFirst D) (binaryFactorFirst_injective D)

theorem binary_factorization_card_le_divisor_card (D : (ZMod 2)[X]) (hD : D ≠ 0) :
    Nat.card (BinaryFactorization D) ≤ Nat.card (MonicDivisor D) := by
  let := Polynomial.fintypeSubtypeMonicDvd D hD
  let := binaryFactorizationFintype D hD
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ (binaryFactorFirst_injective D)

/-- Every actual monic integer factorization determines one element of the
finite binary factorization family counted in the union bound. -/
noncomputable def actualBinaryFactorization {N : ℕ} (A B : ℤ[X]) (hA : A.Monic) (hB : B.Monic)
    (v : Fin N → Bool) (hAB : A*B=signPolynomial v) : BinaryFactorization (allOnes N) :=
  ⟨(A.map (Int.castRingHom (ZMod 2)),B.map (Int.castRingHom (ZMod 2))),
    hA.map _,hB.map _,by rw [← Polynomial.map_mul,hAB]; exact signPolynomial_mod_two v⟩

/-- The factor-pair union has the same exp(O(N/log N)) bound as the divisor
union, with no extra independent choice of the second factor. -/
theorem uniform_binary_factorization_count :
    ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      (Nat.card (BinaryFactorization (allOnes N)):ℝ) ≤
        Real.exp (3*(N:ℝ)/Real.log (N:ℝ)) := by
  obtain ⟨N₀,hN₀,hbound⟩ := uniform_binary_divisor_count
  refine ⟨N₀,hN₀,?_⟩
  intro N hN
  have hc : (Nat.card (BinaryFactorization (allOnes N)):ℝ) ≤
      (Nat.card (MonicDivisor (allOnes N)):ℝ) := by
    exact_mod_cast (binary_factorization_card_le_divisor_card (allOnes N) (allOnes_monic N).ne_zero)
  exact hc.trans (hbound N hN (allOnes N) (allOnes_monic N).ne_zero (allOnes_natDegree N).le)

/-- The factor-pair count is subexponential, uniformly in the degree. This
is the form used to absorb the factorization union into exponential bounds. -/
theorem uniform_subexponential_binary_factorization_count :
    ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (Nat.card (BinaryFactorization (allOnes N)):ℝ) ≤ Real.exp (ε*N) := by
  intro ε hε
  obtain ⟨N₀,hN₀,hbound⟩ := uniform_binary_factorization_count
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hl.eventually_ge_atTop (3/ε))
  refine ⟨max N₀ N₁,?_⟩
  intro N hN
  have hn : 2≤N := hN₀.trans ((le_max_left _ _).trans hN)
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hlow := hN₁ N ((le_max_right _ _).trans hN)
  have hcoef : 3/Real.log (N:ℝ) ≤ ε := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ hε).mp hlow
    linarith
  apply (hbound N ((le_max_left _ _).trans hN)).trans
  apply Real.exp_le_exp.mpr
  simpa only [div_mul_eq_mul_div] using
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N)

#print axioms actualBinaryFactorization
#print axioms uniform_binary_factorization_count
#print axioms uniform_subexponential_binary_factorization_count
end AiMath.Littlewood
