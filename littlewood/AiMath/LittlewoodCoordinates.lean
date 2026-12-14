module

public import AiMath.LittlewoodLifts
public import OdlyzkoPoonen.Probability.OppositeWords

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen

/-- Separate the constant lift bit from the internal coefficient bits. -/
def constantTailEquiv (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun w := (w 0, fun i => w i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨c,w⟩
    rfl

/-- Convert Kogler's xor coordinates to two raw bits in every opposite pair. -/
def rawPairCoordinates (n : ℕ) :
    ((Fin (n/2) → Bool) × ((Fin (n%2) → Bool) × (Fin (n/2) → Bool))) ≃
      (Fin (n/2) → Bool × Bool) × (Fin (n%2) → Bool) where
  toFun p := (fun i => (p.2.2 i, p.2.2 i ^^ p.1 i), p.2.1)
  invFun p := (fun i => (p.1 i).1 ^^ (p.1 i).2, p.2, fun i => (p.1 i).1)
  left_inv p := by
    rcases p with ⟨c,z,u⟩
    apply Prod.ext
    · funext i
      dsimp
      cases u i <;> cases c i <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨w,z⟩
    apply Prod.ext
    · funext i
      dsimp
      rcases w i with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    · rfl

def rawOppositeEquiv (n : ℕ) : (Fin n → Bool) ≃
    (Fin (n/2) → Bool × Bool) × (Fin (n%2) → Bool) :=
  (oppositeWordEquiv n).trans (rawPairCoordinates n)

/-- A positive-degree factor has one constant bit, independent raw opposite
pairs among its internal coefficients, and at most one middle bit. -/
def factorCoordinates (n : ℕ) : (Fin (n+1) → Bool) ≃
    Bool × ((Fin (n/2) → Bool × Bool) × (Fin (n%2) → Bool)) :=
  (constantTailEquiv n).trans (Equiv.prodCongr (Equiv.refl Bool) (rawOppositeEquiv n))

theorem factorCoordinates_constant (n : ℕ) (w : Fin (n+1) → Bool) :
    (factorCoordinates n w).1 = w 0 := rfl

theorem factorCoordinates_pair (n : ℕ) (w : Fin (n+1) → Bool) (i : Fin (n/2)) :
    (factorCoordinates n w).2.1 i =
      (w (lowerWordIndex i).succ, w (upperWordIndex i).succ) := by
  simp [factorCoordinates, constantTailEquiv, rawOppositeEquiv,
    rawPairCoordinates, oppositeWordEquiv, Equiv.prodCongr]

/-- Exact averaging over the fixed constant bit. The other coordinates remain
uniform on the complete product space, without conditioning on a successful
integral lift. -/
theorem factor_probability_coordinates (n : ℕ) (E : (Fin (n+1) → Bool) → Prop) :
    uniformProbability E =
      uniformAverage (fun c : Bool =>
        uniformProbability (fun p : (Fin (n/2) → Bool × Bool) × (Fin (n%2) → Bool) =>
          E ((factorCoordinates n).symm (c,p)))) := by
  calc
    uniformProbability E = uniformProbability (fun p => E ((factorCoordinates n).symm p)) :=
      (uniformProbability_equiv (factorCoordinates n).symm E).symm
    _ = _ := uniformProbability_product_eq_average
      (fun c p => E ((factorCoordinates n).symm (c,p)))

#print axioms factorCoordinates_pair
#print axioms factor_probability_coordinates
end AiMath.Littlewood
