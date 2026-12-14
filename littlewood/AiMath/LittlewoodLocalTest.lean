module

public import AiMath.LittlewoodProductReveal

@[expose] public section

namespace AiMath.Littlewood
abbrev FourBits := Bool × Bool × Bool × Bool
abbrev FourResidues := ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4

def OddResidues (r : FourResidues) : Prop :=
  reduceFour r.1=1 ∧ reduceFour r.2.1=1 ∧
    reduceFour r.2.2.1=1 ∧ reduceFour r.2.2.2=1

def affineResidues (r : FourResidues) (x : FourBits) : FourResidues :=
  (r.1+2*((bitInt x.1 : ZMod 4)+(bitInt x.2.2.1 : ZMod 4)),
   r.2.1+2*((bitInt x.2.1 : ZMod 4)+(bitInt x.2.2.2 : ZMod 4)),
   r.2.2.1+2*((bitInt x.1 : ZMod 4)+(bitInt x.2.2.2 : ZMod 4)),
   r.2.2.2+2*((bitInt x.2.1 : ZMod 4)+(bitInt x.2.2.1 : ZMod 4)))

def signCurrent (r : FourResidues) : ℤ :=
  signOfFour r.1 + signOfFour r.2.1 - signOfFour r.2.2.1 - signOfFour r.2.2.2

def residueShift (r : FourResidues) : FourBits :=
  (decide (r.1=3), decide (r.2.1=3), decide (r.2.2.1=3), decide (r.2.2.2=3))

theorem affine_signCurrent (r : FourResidues) (hr : OddResidues r) (x : FourBits) :
    signCurrent (affineResidues r x) = output (residueShift r) x := by
  obtain ⟨h1,h2,h3,h4⟩ := hr
  simp only [signCurrent, affineResidues, output, residueShift,
    signOfFour_affine _ h1, signOfFour_affine _ h2,
    signOfFour_affine _ h3, signOfFour_affine _ h4, Bool.xor_assoc]

/-- The maximum atom bound after passing from coefficient residues to actual
signs. It is uniform in every fixed shift and every target residue modulo 8. -/
theorem affine_local_test_count (r : FourResidues) (hr : OddResidues r)
    (k : ℕ) (hk : k ∈ List.range 8) :
    (samples.filter (fun x => signCurrent (affineResidues r x) % 8 == k)).length ≤ 12 := by
  simp only [affine_signCurrent r hr]
  exact four_bit_maximum_atom _ (mem_samples _) k hk

theorem four_bit_maximum_atom_mod_eight : ∀ a : FourBits, ∀ k : ZMod 8,
    (samples.filter (fun x => (output a x : ZMod 8) == k)).length ≤ 12 := by decide

/-- The same bound in the ring in which the prescribed current is tested. -/
theorem affine_local_test_mod_eight (r : FourResidues) (hr : OddResidues r) (k : ZMod 8) :
    (samples.filter (fun x => (signCurrent (affineResidues r x) : ZMod 8) == k)).length ≤ 12 := by
  simp only [affine_signCurrent r hr]
  exact four_bit_maximum_atom_mod_eight _ _

noncomputable def revealedProducts {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (hd : 2*j < d) (he : 2*j < e) (x : FourBits) : FourResidues :=
  let au := revealWord u j hj hd (x.1,x.2.1)
  let bv := revealWord v j hj he (x.2.2.1,x.2.2.2)
  ((endLift a au false * endLift b bv false).coeff j,
   (endLift a au true * endLift b bv true).coeff j,
   (endLift a au false * endLift b bv true).coeff j,
   (endLift a au true * endLift b bv false).coeff j)

/-- The coefficient map for the actual four normalized products. -/
theorem revealedProducts_eq_affine {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (hd : 2*j < d) (he : 2*j < e)
    (ha : a ⟨0,by omega⟩=true) (hb : b ⟨0,by omega⟩=true) (x : FourBits) :
    revealedProducts a u b v j hj hd he x =
      affineResidues (revealedProducts a u b v j hj hd he (false,false,false,false)) x := by
  apply Prod.ext
  · simpa only [revealedProducts, affineResidues, endBit, Bool.false_eq_true, reduceIte] using
      revealed_product_affine a u b v j hj hd he ha hb (x.1,x.2.1) (x.2.2.1,x.2.2.2) false false
  · apply Prod.ext
    · simpa only [revealedProducts, affineResidues, endBit, Bool.true_eq, reduceIte] using
        revealed_product_affine a u b v j hj hd he ha hb (x.1,x.2.1) (x.2.2.1,x.2.2.2) true true
    · apply Prod.ext
      · simpa only [revealedProducts, affineResidues, endBit, Bool.false_eq_true, Bool.true_eq, reduceIte] using
          revealed_product_affine a u b v j hj hd he ha hb (x.1,x.2.1) (x.2.2.1,x.2.2.2) false true
      · simpa only [revealedProducts, affineResidues, endBit, Bool.false_eq_true, Bool.true_eq, reduceIte] using
          revealed_product_affine a u b v j hj hd he ha hb (x.1,x.2.1) (x.2.2.1,x.2.2.2) true false

/-- Section 2.4's conditional 3/4 bound for the actual polynomial lift map,
for all degrees and all histories whose four baseline residues are odd. -/
theorem polynomial_local_test_count {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (hd : 2*j < d) (he : 2*j < e)
    (ha : a ⟨0,by omega⟩=true) (hb : b ⟨0,by omega⟩=true)
    (ho : OddResidues (revealedProducts a u b v j hj hd he (false,false,false,false)))
    (k : ℕ) (hk : k ∈ List.range 8) :
    (samples.filter (fun x => signCurrent (revealedProducts a u b v j hj hd he x) % 8 == k)).length ≤ 12 := by
  have hf : (fun x : FourBits => signCurrent (revealedProducts a u b v j hj hd he x) % 8 == k) =
      (fun x : FourBits => signCurrent
        (affineResidues (revealedProducts a u b v j hj hd he (false,false,false,false)) x) % 8 == k) := by
    funext x
    rw [revealedProducts_eq_affine a u b v j hj hd he ha hb x]
  rw [hf]
  exact affine_local_test_count _ ho k hk

#print axioms affine_local_test_count
#print axioms polynomial_local_test_count
end AiMath.Littlewood
