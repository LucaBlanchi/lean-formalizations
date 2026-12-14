module

public import AiMath.QuantumProbabilityAutocorrelation
public import AiMath.QuantumCubePairing

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical
set_option maxHeartbeats 1500000

/-- The probability does not depend on the implementation of finite enumeration. -/
theorem probability_fintype_congr {α : Type*} (I J : Fintype α) (E : α → Prop) :
    @uniformProbability α I E = @uniformProbability α J E := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

/-- Autocorrelation of a uniformly random Boolean sign function at a nonzero
XOR shift, on its original truth-table sample space. -/
theorem cubeAutocorrelation_abs_tail {n : ℕ} (z : Cube n)
    (hz : z ≠ fun _ => false) {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : Cube n → Bool =>
      t≤|finiteAutocorrelation (cubeTranslate z) w|) ≤
      2*Real.exp (-(Fintype.card (Cube n):ℝ)*t^2/4) := by
  obtain ⟨i,hzi,he⟩ := nonzero_translation_has_pairing z hz
  let e := translationPairing z i hzi
  have h := finiteAutocorrelation_abs_tail e (cubeTranslate z) he ht
  have hc : Fintype.card (Cube n) =
      Fintype.card ({j : Fin n // j≠i} → Bool)*2 := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr e
  have hexp : -(Fintype.card (Cube n):ℝ)*t^2/4 =
      -(Fintype.card ({j : Fin n // j≠i} → Bool):ℝ)*t^2/2 := by
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hexp]
  exact (probability_fintype_congr _ _ _).le.trans h

/-- Simultaneous control over all nonzero shifts. -/
theorem cubeAutocorrelation_max_tail {n : ℕ} {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : Cube n → Bool =>
      ∃ z : Cube n, z ≠ (fun _ => false) ∧
        t≤|finiteAutocorrelation (cubeTranslate z) w|) ≤
      (↑(Fintype.card (Cube n)-1):ℝ) *
        (2*Real.exp (-(Fintype.card (Cube n):ℝ)*t^2/4)) := by
  let Z := {z : Cube n // z ≠ fun _ => false}
  have he : (fun w : Cube n → Bool => ∃ z : Cube n,
      z ≠ (fun _ => false) ∧ t≤|finiteAutocorrelation (cubeTranslate z) w|) =
      (fun w => ∃ z : Z, t≤|finiteAutocorrelation (cubeTranslate z.val) w|) := by
    funext w
    apply propext
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨⟨z,hz⟩,h⟩
    · rintro ⟨z,h⟩
      exact ⟨z.val,z.property,h⟩
  rw [he]
  calc
    _ ≤ ∑ z : Z, uniformProbability (fun w : Cube n → Bool =>
      t≤|finiteAutocorrelation (cubeTranslate z.val) w|) := uniformProbability_exists_le_sum _
    _ ≤ ∑ _z : Z, 2*Real.exp (-(Fintype.card (Cube n):ℝ)*t^2/4) := by
      apply Finset.sum_le_sum
      intro z _
      exact cubeAutocorrelation_abs_tail z.val z.property ht
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card Z = Fintype.card (Cube n)-1 := by
        change Fintype.card {z : Cube n // ¬z = (fun _ => false)} = _
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hc]

#print axioms cubeAutocorrelation_abs_tail
end AiMath.Quantum
