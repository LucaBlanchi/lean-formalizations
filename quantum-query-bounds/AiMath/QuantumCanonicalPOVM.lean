module

public import AiMath.QuantumCanonicalColumns
public import AiMath.QuantumRealEffects
public import Mathlib.Tactic.Abel

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

 theorem columnWeights_unit (V : Matrix ι κ ℂ)
    (hmass : (∑ S,∑ i,Complex.normSq (V i S))=1) :
    (∑ S,(columnWeight V S)^2)=1 := by
  simp_rw [columnWeight_sq]
  exact hmass

 theorem normalizedColumns_complement_posSemidef (V : Matrix ι κ ℂ)
    (horth : ∀ S T, S ≠ T → ∑ i,star (V i S)*V i T=0) :
    (1-(normalizedColumns V).conjTranspose*normalizedColumns V).PosSemidef := by
  rw [normalizedColumns_gram V horth]
  have he : (1:Matrix κ κ ℂ)-Matrix.diagonal (fun S =>
      if columnWeight V S=0 then (0:ℂ) else 1)=
      Matrix.diagonal (fun S => if columnWeight V S=0 then (1:ℂ) else 0) := by
    ext S T
    by_cases h : S=T
    · subst T; by_cases ha : columnWeight V S=0 <;> simp [ha]
    · simp [Matrix.diagonal,h,Matrix.one_apply]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro S
  by_cases h : columnWeight V S=0 <;> simp [h]

/-- Compressing a genuine complex POVM through the normalized columns
preserves both positivity constraints, including zero-weight coordinates. -/
theorem compressed_canonical_effect_binary (V : Matrix ι κ ℂ)
    (horth : ∀ S T, S ≠ T → ∑ i,star (V i S)*V i T=0)
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    ((normalizedColumns V).conjTranspose*G*normalizedColumns V).PosSemidef ∧
    (1-(normalizedColumns V).conjTranspose*G*normalizedColumns V).PosSemidef := by
  let T := normalizedColumns V
  refine ⟨hG.conjTranspose_mul_mul_same T,?_⟩
  have hc := (normalizedColumns_complement_posSemidef V horth).add
    (hGc.conjTranspose_mul_mul_same T)
  have he : (1-T.conjTranspose*T)+T.conjTranspose*(1-G)*T=
      1-T.conjTranspose*G*T := by
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    abel
  rwa [he] at hc

 theorem compressed_effect_quadratic (T : Matrix ι κ ℂ) (G : Matrix ι ι ℂ)
    (y : κ → ℂ) :
    star (T *ᵥ y) ⬝ᵥ (G *ᵥ (T *ᵥ y)) =
      star y ⬝ᵥ ((T.conjTranspose*G*T) *ᵥ y) := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

 theorem normalizedColumns_Born_transport (V : Matrix ι κ ℂ) (G : Matrix ι ι ℂ)
    (x : κ → ℂ) :
    star (V *ᵥ x) ⬝ᵥ (G *ᵥ (V *ᵥ x)) =
      star (Matrix.diagonal (fun S => (columnWeight V S : ℂ)) *ᵥ x) ⬝ᵥ
      (((normalizedColumns V).conjTranspose*G*normalizedColumns V) *ᵥ
        (Matrix.diagonal (fun S => (columnWeight V S : ℂ)) *ᵥ x)) := by
  have hv : V *ᵥ x=normalizedColumns V *ᵥ
      (Matrix.diagonal (fun S => (columnWeight V S : ℂ)) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec,← normalizedColumns_factor V]
  rw [hv]
  exact compressed_effect_quadratic _ _ _

/-- Every orthogonal-coefficient complex state family with a complex binary
POVM has identical real canonical probabilities, with genuine nonnegative
unit weights and a genuine real binary POVM. No optimizer or filler columns. -/
theorem canonical_real_measurement (V : Matrix ι κ ℂ)
    (horth : ∀ S T, S ≠ T → ∑ i,star (V i S)*V i T=0)
    (hmass : (∑ S,∑ i,Complex.normSq (V i S))=1)
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (hGc : (1-G).PosSemidef) :
    ∃ (u : κ → ℝ) (E : Matrix κ κ ℝ),
      (∀ S,0 ≤ u S) ∧ (∑ S,(u S)^2)=1 ∧ E.PosSemidef ∧ (1-E).PosSemidef ∧
      ∀ a : κ → ℝ,
        (star (V *ᵥ (fun S => (a S : ℂ))) ⬝ᵥ
          (G *ᵥ (V *ᵥ (fun S => (a S : ℂ))))).re =
          (fun S => u S*a S) ⬝ᵥ (E *ᵥ (fun S => u S*a S)) := by
  let K := (normalizedColumns V).conjTranspose*G*normalizedColumns V
  have hK := compressed_canonical_effect_binary V horth G hG hGc
  have hE := realEffect_binary K hK.1 hK.2
  refine ⟨columnWeight V,realEffect K,columnWeight_nonneg V,columnWeights_unit V hmass,
    hE.1,hE.2,?_⟩
  intro a
  let y : κ → ℝ := fun S => columnWeight V S*a S
  have hy : Matrix.diagonal (fun S => (columnWeight V S : ℂ)) *ᵥ
      (fun S => (a S : ℂ))=(fun S => (y S : ℂ)) := by
    ext S
    simp [Matrix.mulVec_diagonal,y]
  have hb := congrArg Complex.re (normalizedColumns_Born_transport V G (fun S => (a S : ℂ)))
  rw [hy] at hb
  exact hb.trans (realEffect_quadratic K y).symm

#print axioms compressed_canonical_effect_binary
#print axioms canonical_real_measurement
end AiMath.Quantum
