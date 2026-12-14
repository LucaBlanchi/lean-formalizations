module

public import AiMath.QuantumHammingPacketReadout
public import AiMath.QuantumHammingConsistencyTwoStep

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

def sampledRadialField (n : ℕ) (x : Cube n) (v : ℝ → ℝ × ℝ) :
    EuclideanSpace ℂ (RadialIndex n x) :=
  WithLp.toLp 2 (fun r =>
    ((if r.2 then (v (r.1.val:ℝ)).1 else (v (r.1.val:ℝ)).2:ℝ):ℂ))

def sampledPhysicalField (n : ℕ) (x : Cube n) (v : ℝ → ℝ × ℝ) :
    EuclideanSpace ℂ (MatchingWalkPort n) := matchingRadialEmbedding n x (sampledRadialField n x v)

theorem sampledRadialPacket_eq_field (n : ℕ) (x : Cube n) (f : ℝ → ℝ) :
    sampledRadialPacket n x f=sampledRadialField n x (vectorPacket n (radialBias x) f) := by
  ext r
  rcases r with ⟨j,b⟩
  cases b <;> rfl

theorem sampledRadialField_sub (n : ℕ) (x : Cube n) (u v : ℝ → ℝ × ℝ) :
    sampledRadialField n x (u-v)=sampledRadialField n x u-sampledRadialField n x v := by
  ext r
  rcases r with ⟨j,b⟩
  cases b <;> simp [sampledRadialField]

theorem sampledRadialField_add (n : ℕ) (x : Cube n) (u v : ℝ → ℝ × ℝ) :
    sampledRadialField n x (u+v)=sampledRadialField n x u+sampledRadialField n x v := by
  ext r
  rcases r with ⟨j,b⟩
  cases b <;> simp [sampledRadialField]

theorem sampledRadialField_norm_sq (n : ℕ) (x : Cube n) (v : ℝ → ℝ × ℝ) :
    ‖sampledRadialField n x v‖^2=
      ∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1),
        (((v (j.val:ℝ)).1)^2+((v (j.val:ℝ)).2)^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ r : RadialIndex n x, ‖(sampledRadialField n x v).ofLp r‖^2)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp [sampledRadialField,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem sampledPhysicalField_norm_sq (n : ℕ) (x : Cube n) (v : ℝ → ℝ × ℝ) :
    ‖sampledPhysicalField n x v‖^2=
      ∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1),
        (((v (j.val:ℝ)).1)^2+((v (j.val:ℝ)).2)^2) := by
  rw [sampledPhysicalField,(matchingRadialEmbedding n x).norm_map,sampledRadialField_norm_sq]

#print axioms sampledRadialPacket_eq_field
#print axioms sampledPhysicalField_norm_sq
end
end AiMath.Quantum.Hamming
