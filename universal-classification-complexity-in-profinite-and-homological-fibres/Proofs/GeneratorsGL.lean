module

public import Proofs.Marks

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

abbrev Mat (K : Type) [CommRing K] := (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)

section
variable {K : Type} [CommRing K]

def shift (a : K) : Mat K where
  toFun x := vec (x 0 + a*x 1) (x 1)
  invFun x := vec (x 0 - a*x 1) (x 1)
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' c x := by funext i; fin_cases i <;> simp; ring

def turn (K : Type) [CommRing K] : Mat K where
  toFun x := vec (-x 1) (x 0)
  invFun x := vec (x 1) (-x 0)
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; ring
  map_smul' c x := by funext i; fin_cases i <;> simp

def leg (a b : K) := shift b * turn K * shift (-a)

lemma shift_apply (a : K) (x : Fin 2 → K) : shift a x = vec (x 0 + a*x 1) (x 1) := rfl
lemma shift_inv (a : K) : (shift a)⁻¹ = shift (-a) := by
  ext x i
  change vec (x 0 - a*x 1) (x 1) i = vec _ _ i
  simp [sub_eq_add_neg]

lemma leg_apply (a b : K) (x : Fin 2 → K) :
    leg a b x = vec (-x 1 + b*(x 0 + -a*x 1)) (x 0 + -a*x 1) := rfl
lemma leg_inv (a b : K) (x : Fin 2 → K) :
    (leg a b)⁻¹ x = vec (x 1 - -a*(-(x 0 - b*x 1))) (-(x 0 - b*x 1)) := rfl

variable {n : ℕ}

def gen (K : Type) [CommRing K] : Option (Fin n) → Mat K
| none => shift (10 * period n)
| some i => leg (10 * pos (i,false)) (10 * pos (i,true))

end

def integral (T : Mat ℤ) : MulAut Plane where
  toFun x := .ofAdd (T x.toAdd)
  invFun x := .ofAdd (T.symm x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp

abbrev W (n : ℕ) := FreeGroup (Option (Fin n))

def rho (n : ℕ) : W n →* Aut := FreeGroup.lift (gen ℚ)
def sigma (n : ℕ) : W n →* MulAut Plane := FreeGroup.lift (integral ∘ gen ℤ)

variable {n : ℕ}

lemma compatibility (w : W n) (x : Plane) :
    rho n w (inc x) = inc (sigma n w x) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i =>
    simp only [rho,sigma,FreeGroup.lift_apply_of,Function.comp_apply]
    change _ = inc (.ofAdd (gen ℤ i x.toAdd))
    cases i <;> funext j <;> fin_cases j <;> simp [gen,inc,shift_apply,leg_apply]
  | inv_of i =>
    apply (rho n (FreeGroup.of i)).injective
    rw [map_inv,← LinearEquiv.mul_apply,mul_inv_cancel,map_inv]
    have h (x : Plane) : rho n (FreeGroup.of i) (inc x) = inc (sigma n (FreeGroup.of i) x) := by
      simp only [rho,sigma,FreeGroup.lift_apply_of,Function.comp_apply]
      change _ = inc (.ofAdd (gen ℤ i x.toAdd))
      cases i <;> funext j <;> fin_cases j <;> simp [gen,inc,shift_apply,leg_apply]
    rw [h]; simp
  | mul u v ha hb => simp [ha,hb]

end ProfiniteFibres.Line
