module

public import AiMath.QuantumCube

@[expose] public section

namespace AiMath.Quantum

/-- Translation on the Boolean cube, written explicitly as coordinatewise XOR. -/
def cubeTranslate {n : ℕ} (z x : Cube n) : Cube n := fun j => xor (x j) (z j)

/-- Every nonzero cube translation consists of disjoint pairs. The first
coordinate selects a representative with bit i false, twisting the remaining
coordinates by z when the original bit i is true. -/
def translationPairing {n : ℕ} (z : Cube n) (i : Fin n) (hzi : z i = true) :
    Cube n ≃ (({j : Fin n // j ≠ i} → Bool) × Bool) where
  toFun x := (fun j => xor (x j) (x i && z j), x i)
  invFun v j := if h : j=i then v.2 else xor (v.1 ⟨j,h⟩) (v.2 && z j)
  left_inv x := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp only [dif_neg h]
      cases hxj : x j <;> cases hxi : x i <;> cases hzj : z j <;>
        simp [hxj, hxi, hzj]
  right_inv v := by
    obtain ⟨a,b⟩ := v
    apply Prod.ext
    · funext j
      simp only [dite_true, Subtype.coe_prop, dite_false]
      have hji : (j : Fin n) ≠ i := j.property
      simp only [hji, dif_neg, dite_true]
      cases ha : a j <;> cases hb : b <;> cases hz : z j <;> simp [ha,hb,hz]
    · simp

/-- The pairing identifies a translation with swapping the two points in each pair. -/
theorem translationPairing_conjugates {n : ℕ} (z : Cube n) (i : Fin n)
    (hzi : z i = true) (x : Cube n) :
    translationPairing z i hzi (cubeTranslate z x) =
      ((translationPairing z i hzi x).1, !((translationPairing z i hzi x).2)) := by
  apply Prod.ext
  · funext j
    change xor (xor (x j) (z j)) (xor (x i) (z i) && z j) = xor (x j) (x i && z j)
    cases hxj : x j <;> cases hxi : x i <;> cases hzj : z j <;>
      simp [hxj,hxi,hzj,hzi]
  · change xor (x i) (z i) = !(x i)
    cases hx : x i <;> simp [hx,hzi]

 theorem nonzero_translation_has_pairing {n : ℕ} (z : Cube n)
    (hz : z ≠ fun _ => false) :
    ∃ i : Fin n, ∃ hzi : z i = true,
      ∀ x : Cube n, translationPairing z i hzi (cubeTranslate z x) =
        ((translationPairing z i hzi x).1, !((translationPairing z i hzi x).2)) := by
  have hh : ∃ i, z i = true := by
    by_contra h
    apply hz
    funext i
    have hi := not_exists.mp h i
    cases hzi : z i <;> simp_all
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,hi,translationPairing_conjugates z i hi⟩

#print axioms translationPairing_conjugates
end AiMath.Quantum
