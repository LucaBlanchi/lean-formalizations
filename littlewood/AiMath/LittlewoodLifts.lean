module

public import AiMath.LittlewoodModel
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

def bitInt (b : Bool) : ℤ := if b then 1 else 0

def liftCoefficient (a u : Bool) : ZMod 4 := (bitInt a + 2*bitInt u : ℤ)

theorem liftCoefficient_injective (a : Bool) :
    Function.Injective (liftCoefficient a) := by
  cases a <;> decide

def reduceFour : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- Every coefficient with the fixed binary reduction has exactly the two
canonical lifts obtained by choosing its lift bit. -/
theorem coefficient_lifts_complete : ∀ a : Bool, ∀ z : ZMod 4,
    reduceFour z = (bitInt a : ZMod 2) ↔ ∃ u : Bool, liftCoefficient a u = z := by
  decide

theorem binaryCoefficient_complete : ∀ z : ZMod 2,
    ∃ a : Bool, (bitInt a : ZMod 2)=z := by decide

/-- The reduction word exists for every integral polynomial, so choosing a
fixed reduction in subsequent arguments does not restrict the factor family. -/
theorem integral_reduction_word (d : ℕ) (A : ℤ[X]) :
    ∃ a : Fin d → Bool, ∀ i : Fin d,
      (A.coeff i.val : ZMod 2) = (bitInt (a i) : ZMod 2) := by
  classical
  have h : ∀ i : Fin d, ∃ a : Bool, (bitInt a : ZMod 2)=(A.coeff i.val : ZMod 2) := by
    intro i
    exact binaryCoefficient_complete _
  choose a ha using h
  exact ⟨a, fun i => (ha i).symm⟩

/-- Canonical monic lifts of a fixed binary coefficient word. All coefficients
below the leading one have one independent bit of lifting freedom. -/
noncomputable def liftPolynomial {d : ℕ} (a u : Fin d → Bool) : (ZMod 4)[X] :=
  ofFn d (fun i => liftCoefficient (a i) (u i)) + X^d

theorem liftPolynomial_coeff_low {d : ℕ} (a u : Fin d → Bool) (i : ℕ) (hi : i < d) :
    (liftPolynomial a u).coeff i = liftCoefficient (a ⟨i,hi⟩) (u ⟨i,hi⟩) := by
  simp [liftPolynomial, ofFn_coeff_eq_val_of_lt _ hi, coeff_X_pow, ne_of_lt hi]

theorem liftPolynomial_injective {d : ℕ} (a : Fin d → Bool) :
    Function.Injective (liftPolynomial a) := by
  intro u v h
  funext i
  apply liftCoefficient_injective (a i)
  have hc := congrArg (fun p : (ZMod 4)[X] => p.coeff i.val) h
  simpa only [liftPolynomial_coeff_low _ _ _ i.isLt] using hc

theorem liftPolynomial_coeff_high {d : ℕ} (a u : Fin d → Bool) (i : ℕ) (hi : d ≤ i) :
    (liftPolynomial a u).coeff i = if i = d then 1 else 0 := by
  simp [liftPolynomial, ofFn_coeff_eq_zero_of_ge _ hi, coeff_X_pow, eq_comm]

/-- The parameterization contains every monic polynomial lifting the chosen
binary word, with no restriction on the residues of the lower coefficients. -/
theorem liftPolynomial_complete {d : ℕ} (a : Fin d → Bool) (p : (ZMod 4)[X])
    (htop : p.coeff d=1) (habove : ∀ i, d < i → p.coeff i=0)
    (hred : ∀ i : Fin d, reduceFour (p.coeff i.val) = (bitInt (a i) : ZMod 2)) :
    ∃ u : Fin d → Bool, liftPolynomial a u=p := by
  classical
  have hc : ∀ i : Fin d, ∃ u : Bool, liftCoefficient (a i) u=p.coeff i.val := by
    intro i
    exact (coefficient_lifts_complete (a i) (p.coeff i.val)).mp (hred i)
  choose u hu using hc
  refine ⟨u, ?_⟩
  ext i
  by_cases hi : i < d
  · rw [liftPolynomial_coeff_low _ _ _ hi]
    exact hu ⟨i,hi⟩
  · rw [liftPolynomial_coeff_high _ _ _ (by omega)]
    by_cases h : i = d
    · subst i
      simp [htop]
    · rw [ite_eq_right h, habove i (by omega)]

/-- Decoding the odd residues of a product into signs. -/
theorem sign_decodes_odd_residue : ∀ z : ZMod 4, reduceFour z=1 →
    (sign (decide (z=3)) : ZMod 4)=z := by decide

/-- The multiplication map used in the manuscript: it is defined on every
pair of lift bits, even when the pair has no integral factorization lift. -/
noncomputable def liftPairWord {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (w : (Fin d → Bool) × (Fin e → Bool)) : Fin (d+e) → Bool :=
  fun i => decide (((liftPolynomial a w.1)*(liftPolynomial b w.2)).coeff i.val = 3)

/-- Any integral sign polynomial whose coefficient residues agree with the
lifted product is the image of that pair. This needs only agreement modulo
four; no choice of higher integral coefficients is required. -/
theorem liftPairWord_recovers {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (w : (Fin d → Bool) × (Fin e → Bool)) (v : Fin (d+e) → Bool)
    (h : ∀ i : Fin (d+e),
      ((liftPolynomial a w.1)*(liftPolynomial b w.2)).coeff i.val =
        (sign (v i) : ZMod 4)) : liftPairWord a b w=v := by
  funext i
  simp only [liftPairWord, h]
  cases v i <;> decide

/-- Every monic integral factor is represented by the complete lift space
for its fixed binary reduction. -/
theorem integral_factor_lift {d : ℕ} (a : Fin d → Bool) (A : ℤ[X])
    (hmonic : A.Monic) (hdegree : A.natDegree=d)
    (hred : ∀ i : Fin d, (A.coeff i.val : ZMod 2) = (bitInt (a i) : ZMod 2)) :
    ∃ u : Fin d → Bool, liftPolynomial a u = A.map (Int.castRingHom (ZMod 4)) := by
  apply liftPolynomial_complete
  · rw [coeff_map]
    have ht : A.coeff d=1 := by rw [← hdegree]; exact hmonic
    simp [ht]
  · intro i hi
    rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · intro i
    rw [coeff_map]
    change reduceFour (A.coeff i.val : ZMod 4) = _
    rw [map_intCast]
    exact hred i

/-- The factor-pair map covers every actual factorization P=A B with the
fixed reductions. This supplies the witnesses needed for the image bound. -/
theorem integral_factorization_in_image {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (ha : ∀ i : Fin d, (A.coeff i.val : ZMod 2) = (bitInt (a i) : ZMod 2))
    (hb : ∀ i : Fin e, (B.coeff i.val : ZMod 2) = (bitInt (b i) : ZMod 2))
    (v : Fin (d+e) → Bool) (hp : A*B=signPolynomial v) :
    ∃ w, liftPairWord a b w=v ∧
      liftPolynomial a w.1 = A.map (Int.castRingHom (ZMod 4)) ∧
      liftPolynomial b w.2 = B.map (Int.castRingHom (ZMod 4)) := by
  obtain ⟨u,hu⟩ := integral_factor_lift a A hA hd ha
  obtain ⟨w,hw⟩ := integral_factor_lift b B hB he hb
  refine ⟨(u,w), ?_, hu, hw⟩
  apply liftPairWord_recovers
  intro i
  rw [hu, hw, ← Polynomial.map_mul, hp, coeff_map, signPolynomial_coeff_low _ _ i.isLt]
  rfl

#print axioms integral_factor_lift
#print axioms integral_factorization_in_image
#print axioms liftPolynomial_complete
#print axioms liftPairWord_recovers

/-- The factor-pair sample space and sign-polynomial sample space have exactly
the same cardinality. No uniformity of the multiplication map is asserted. -/
theorem lift_pair_card (d e : ℕ) :
    Fintype.card ((Fin d → Bool) × (Fin e → Bool)) =
      Fintype.card (Fin (d+e) → Bool) := by
  simp [pow_add]

/-- The image of any exceptional set of lift pairs has at most its cardinality. -/
theorem lift_image_card {d e : ℕ}
    (f : ((Fin d → Bool) × (Fin e → Bool)) → (Fin (d+e) → Bool))
    (s : Finset ((Fin d → Bool) × (Fin e → Bool))) :
    (s.image f).card ≤ s.card := Finset.card_image_le

/-- The cardinality comparison of section 2.2, including the normalization
by the exact two sample-space sizes. Arbitrary collisions are allowed. -/
theorem lift_image_probability {d e : ℕ}
    (f : ((Fin d → Bool) × (Fin e → Bool)) → (Fin (d+e) → Bool))
    (s : Finset ((Fin d → Bool) × (Fin e → Bool))) :
    ((s.image f).card : ℚ) / 2^(d+e) ≤
      (s.card : ℚ) / (Fintype.card ((Fin d → Bool) × (Fin e → Bool)) : ℚ) := by
  rw [lift_pair_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast lift_image_card f s

#print axioms liftPolynomial_injective
#print axioms lift_pair_card
#print axioms lift_image_probability
end AiMath.Littlewood
