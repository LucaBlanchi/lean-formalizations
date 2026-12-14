module

public import AiMath.LittlewoodLocalTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

def pairAffineResidues (r : FourResidues) (x : Bool × Bool) : FourResidues :=
  (r.1+2*(bitInt x.1 : ZMod 4), r.2.1+2*(bitInt x.2 : ZMod 4),
   r.2.2.1+2*(bitInt x.2 : ZMod 4), r.2.2.2+2*(bitInt x.1 : ZMod 4))

def ActiveResidues (r : FourResidues) : Prop :=
  signOfFour r.1 ≠ signOfFour r.2.2.2 ∨ signOfFour r.2.1 ≠ signOfFour r.2.2.1

lemma signOfFour_single (r : ZMod 4) (hr : reduceFour r=1) (x : Bool) :
    signOfFour (r+2*(bitInt x : ZMod 4))=sign (decide (r=3) ^^ x) := by
  simpa [bitInt] using signOfFour_affine r hr x false

theorem pair_sign_current (r : FourResidues) (hr : OddResidues r) (x : Bool × Bool) :
    signCurrent (pairAffineResidues r x) =
      pairOutput (residueShift r).1 (residueShift r).2.1
        (residueShift r).2.2.1 (residueShift r).2.2.2 x := by
  obtain ⟨h1,h2,h3,h4⟩ := hr
  simp only [signCurrent, pairAffineResidues, pairOutput, residueShift,
    signOfFour_single _ h1, signOfFour_single _ h2,
    signOfFour_single _ h3, signOfFour_single _ h4]

/-- Predictability after returning from sign bits to coefficient residues. -/
theorem active_residues_predictable (r : FourResidues) (hr : OddResidues r)
    (x : Bool × Bool) : ActiveResidues (pairAffineResidues r x) ↔ ActiveResidues r := by
  obtain ⟨h1,h2,h3,h4⟩ := hr
  dsimp only [ActiveResidues, pairAffineResidues]
  rw [signOfFour_single _ h1, signOfFour_single _ h4,
    signOfFour_single _ h2, signOfFour_single _ h3]
  simp only [signOfFour]
  generalize decide (r.1=3)=a
  generalize decide (r.2.1=3)=b
  generalize decide (r.2.2.1=3)=c
  generalize decide (r.2.2.2=3)=d
  rcases x with ⟨u,v⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> decide

theorem active_residues_iff (r : FourResidues) :
    ActiveResidues r ↔ pairActive (residueShift r).1 (residueShift r).2.1
      (residueShift r).2.2.1 (residueShift r).2.2.2 = true := by
  simp only [ActiveResidues, residueShift, signOfFour]
  generalize decide (r.1=3)=a
  generalize decide (r.2.1=3)=b
  generalize decide (r.2.2.1=3)=c
  generalize decide (r.2.2.2=3)=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem two_bit_maximum_atom_mod_eight : ∀ a b c d : Bool,
    pairActive a b c d = true → ∀ k : ZMod 8,
    (pairSamples.filter (fun x => (pairOutput a b c d x : ZMod 8) == k)).length ≤ 2 := by decide

/-- The active-step bound for the coefficient-residue test in section 2.5. -/
theorem active_local_test_count (r : FourResidues) (hr : OddResidues r)
    (ha : ActiveResidues r) (k : ZMod 8) :
    (pairSamples.filter (fun x => (signCurrent (pairAffineResidues r x) : ZMod 8) == k)).length ≤ 2 := by
  simp only [pair_sign_current r hr]
  exact two_bit_maximum_atom_mod_eight _ _ _ _ ((active_residues_iff r).mp ha) k

noncomputable def smallRevealedProducts {e : ℕ} (f g : (ZMod 4)[X])
    (b v : Fin e → Bool) (j : ℕ) (hj : 0 < j) (he : 2*j < e)
    (x : Bool × Bool) : FourResidues :=
  let bv := revealWord v j hj he x
  ((f * endLift b bv false).coeff j, (g * endLift b bv true).coeff j,
   (f * endLift b bv true).coeff j, (g * endLift b bv false).coeff j)

/-- The factor held fixed may have any degree, including a degree below j. -/
theorem smallProducts_eq_affine {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (he : 2*j < e) (hb : b ⟨0,by omega⟩=true)
    (x : Bool × Bool) :
    smallRevealedProducts f g b v j hj he x =
      pairAffineResidues (smallRevealedProducts f g b v j hj he (false,false)) x := by
  apply Prod.ext
  · simpa only [smallRevealedProducts, pairAffineResidues, endBit, Bool.false_eq_true, reduceIte] using
      fixed_factor_product_affine f hf b v j hj he hb x false
  · apply Prod.ext
    · simpa only [smallRevealedProducts, pairAffineResidues, endBit, Bool.true_eq, reduceIte] using
        fixed_factor_product_affine g hg b v j hj he hb x true
    · apply Prod.ext
      · simpa only [smallRevealedProducts, pairAffineResidues, endBit, Bool.true_eq, reduceIte] using
          fixed_factor_product_affine f hf b v j hj he hb x true
      · simpa only [smallRevealedProducts, pairAffineResidues, endBit, Bool.false_eq_true, reduceIte] using
          fixed_factor_product_affine g hg b v j hj he hb x false

theorem small_polynomial_activity_predictable {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (he : 2*j < e) (hb : b ⟨0,by omega⟩=true)
    (ho : OddResidues (smallRevealedProducts f g b v j hj he (false,false))) (x : Bool × Bool) :
    ActiveResidues (smallRevealedProducts f g b v j hj he x) ↔
      ActiveResidues (smallRevealedProducts f g b v j hj he (false,false)) := by
  rw [smallProducts_eq_affine f g hf hg b v j hj he hb x]
  exact active_residues_predictable _ ho x

theorem small_polynomial_local_test_count {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (he : 2*j < e) (hb : b ⟨0,by omega⟩=true)
    (ho : OddResidues (smallRevealedProducts f g b v j hj he (false,false)))
    (ha : ActiveResidues (smallRevealedProducts f g b v j hj he (false,false))) (k : ZMod 8) :
    (pairSamples.filter (fun x =>
      (signCurrent (smallRevealedProducts f g b v j hj he x) : ZMod 8) == k)).length ≤ 2 := by
  have hmap : (fun x : Bool × Bool =>
      (signCurrent (smallRevealedProducts f g b v j hj he x) : ZMod 8) == k) =
      (fun x : Bool × Bool => (signCurrent
        (pairAffineResidues (smallRevealedProducts f g b v j hj he (false,false)) x) : ZMod 8) == k) := by
    funext x
    rw [smallProducts_eq_affine f g hf hg b v j hj he hb x]
  rw [hmap]
  exact active_local_test_count _ ho ha k
#print axioms small_polynomial_activity_predictable
#print axioms small_polynomial_local_test_count
#print axioms active_residues_predictable
#print axioms active_local_test_count
end AiMath.Littlewood
