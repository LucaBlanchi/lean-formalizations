module

public import AiMath.LittlewoodEndpointSigns
public import OdlyzkoPoonen.Probability.UniformTransport
public import OdlyzkoPoonen.Probability.AverageBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Split the actual sign-word sample into its constant sign and all interior
signs. This is a bijection, not an assumed conditional distribution. -/
def endpointWordEquiv (m : ℕ) : (Fin (m+1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun v := (v 0,Fin.tail v)
  invFun v := Fin.cons v.1 v.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  right_inv v := by
    rcases v with ⟨s,w⟩
    apply Prod.ext <;> simp

theorem uniformProbability_endpoint_sign_split (m : ℕ) (E : ℤ[X] → Prop) :
    uniformProbability (fun v : Fin (m+1) → Bool => E (signPolynomial v)) =
      uniformAverage (fun s : Bool => uniformProbability (fun w : Fin m → Bool =>
        E (endpointSignPolynomial s w))) := by
  calc
    _ = uniformProbability (fun v : Bool × (Fin m → Bool) => E (endpointSignPolynomial v.1 v.2)) :=
      (uniformProbability_equiv (endpointWordEquiv m).symm (fun v => E (signPolynomial v))).symm
    _ = _ := uniformProbability_product_eq_average
      (fun (s : Bool) (w : Fin m → Bool) => E (endpointSignPolynomial s w))

/-- When the constant sign is negative, flip the upper member of each
opposite pair. This will turn the signed reciprocal sum into ordinary pair
sums; the central position, when present, stays unflipped. -/
def signTwist {m : ℕ} (s : Bool) (w : Fin m → Bool) : Fin m → Bool :=
  fun i => if s && decide (i.rev.val<m/2) then !w i else w i

theorem signTwist_involutive {m : ℕ} (s : Bool) : Function.Involutive (@signTwist m s) := by
  intro w
  funext i
  dsimp only [signTwist]
  split_ifs <;> simp_all only [Bool.not_not]

def signTwistEquiv {m : ℕ} (s : Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := signTwist s
  invFun := signTwist s
  left_inv := signTwist_involutive s
  right_inv := signTwist_involutive s

theorem uniformProbability_signTwist {m : ℕ} (s : Bool) (E : (Fin m → Bool) → Prop) :
    uniformProbability (fun w => E (signTwist s w))=uniformProbability E :=
  uniformProbability_equiv (signTwistEquiv s) E

#print axioms uniformProbability_endpoint_sign_split
#print axioms uniformProbability_signTwist
end AiMath.Littlewood
