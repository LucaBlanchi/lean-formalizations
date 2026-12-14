module

public import AiMath.LittlewoodCoordinates
public import AiMath.LittlewoodLocalTest

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen

/-- Split a uniformly sampled finite word into its first m coordinates and
its unused tail, with no restriction on either part. -/
def prefixCoordinates (α : Type*) (n m : ℕ) (hm : m≤n) :
    (Fin n → α) ≃ (Fin m → α) × (Fin (n-m) → α) where
  toFun w := (fun i => w ⟨i.val,by omega⟩, fun i => w ⟨m+i.val,by omega⟩)
  invFun p := fun i => if h : i.val<m then p.1 ⟨i.val,h⟩ else p.2 ⟨i.val-m,by omega⟩
  left_inv w := by
    funext i
    dsimp
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.isLt]
    · funext i
      have hn : ¬ m+i.val<m := by omega
      simp only [dite_eq_right hn]
      apply congrArg p.2
      apply Fin.ext
      dsimp
      omega

def prefixShuffle (α β γ δ : Type*) :
    α × ((β × γ) × δ) ≃ β × (α × (γ × δ)) where
  toFun p := (p.2.1.1,p.1,p.2.1.2,p.2.2)
  invFun p := (p.2.1,((p.1,p.2.2.1),p.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev FactorUnused (n m : ℕ) :=
  Bool × ((Fin (n/2-m) → Bool × Bool) × (Fin (n%2) → Bool))

/-- First m raw pairs, followed by all unused constant, outer and central
coordinates of a factor of degree n+1. -/
def factorPrefixCoordinates (n m : ℕ) (hm : m≤n/2) :
    (Fin (n+1) → Bool) ≃ (Fin m → Bool × Bool) × FactorUnused n m :=
  (factorCoordinates n).trans
    ((Equiv.prodCongr (Equiv.refl Bool)
      (Equiv.prodCongr (prefixCoordinates (Bool × Bool) (n/2) m hm)
        (Equiv.refl (Fin (n%2) → Bool)))).trans
      (prefixShuffle _ _ _ _))

lemma factorPrefixCoordinates_pair (n m : ℕ) (hm : m≤n/2)
    (w : Fin (n+1) → Bool) (i : Fin m) :
    (factorPrefixCoordinates n m hm w).1 i =
      (w (lowerWordIndex ⟨i.val,by omega⟩).succ,
        w (upperWordIndex ⟨i.val,by omega⟩).succ) := by
  exact factorCoordinates_pair n w ⟨i.val,by omega⟩

/-- Interleave the first m raw pairs of two factors into m independent
four-bit reveals, leaving all other coordinates separate. -/
def combineReveals (m : ℕ) (R S : Type*) :
    ((Fin m → Bool × Bool) × R) × ((Fin m → Bool × Bool) × S) ≃
      (Fin m → FourBits) × (R × S) where
  toFun p := (fun i => ((p.1.1 i).1,(p.1.1 i).2,(p.2.1 i).1,(p.2.1 i).2),p.1.2,p.2.2)
  invFun p := ((fun i => ((p.1 i).1,(p.1 i).2.1),p.2.1),
    (fun i => ((p.1 i).2.2.1,(p.1 i).2.2.2),p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def liftPairCoordinates (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) :
    ((Fin (n+1) → Bool) × (Fin (k+1) → Bool)) ≃
      (Fin m → FourBits) × (FactorUnused n m × FactorUnused k m) :=
  (Equiv.prodCongr (factorPrefixCoordinates n m hn) (factorPrefixCoordinates k m hk)).trans
    (combineReveals m _ _)

/-- Exact averaging over unused bits. The inner m four-bit words have the
full uniform product distribution on 16^m outcomes. -/
theorem liftPair_probability_coordinates (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (E : ((Fin (n+1) → Bool) × (Fin (k+1) → Bool)) → Prop) :
    uniformProbability E =
      uniformAverage (fun z : FactorUnused n m × FactorUnused k m =>
        uniformProbability (fun w : Fin m → FourBits =>
          E ((liftPairCoordinates n k m hn hk).symm (w,z)))) := by
  calc
    uniformProbability E = uniformProbability (fun p =>
      E ((liftPairCoordinates n k m hn hk).symm p)) :=
      (uniformProbability_equiv (liftPairCoordinates n k m hn hk).symm E).symm
    _ = _ := by
      rw [← uniformProbability_equiv (Equiv.prodComm _ _)
        (fun p => E ((liftPairCoordinates n k m hn hk).symm p))]
      exact uniformProbability_product_eq_average
        (fun z w => E ((liftPairCoordinates n k m hn hk).symm (w,z)))

#print axioms factorPrefixCoordinates_pair
#print axioms liftPair_probability_coordinates
end AiMath.Littlewood
