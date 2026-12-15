module

public import Matrices.AdelicAdditiveVolume
public import Matrices.AdelicAdditiveBlichfeldt
public import Matrices.AdelicGL

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev AdelicVector (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  Fin n → AdeleRing (𝓞 K) K

def adelicDiagonalVector (x : Fin n → K) : AdelicVector K n :=
  fun i => algebraMap K (AdeleRing (𝓞 K) K) (x i)

def adelicVectorCell (K : Type*) [Field K] [NumberField K] (n : ℕ) : Set (AdelicVector K n) :=
  Set.pi Set.univ fun _ => additiveAdeleCell (𝓞 K) K

def adelicVectorHaar (K : Type*) [Field K] [NumberField K] (n : ℕ) : Measure (AdelicVector K n) :=
  Measure.pi (fun _ => additiveAdeleHaar (𝓞 K) K)

instance adelicVectorHaar_haar :
    (adelicVectorHaar K n).IsAddHaarMeasure := by
  unfold adelicVectorHaar
  infer_instance

theorem adelicVectorHaar_cell :
    adelicVectorHaar K n (adelicVectorCell K n) = 1 := by
  rw [adelicVectorCell,adelicVectorHaar,Measure.pi_pi]
  simp [additiveAdeleHaar_cell]

def adelicVectorAction (g : AdelicGL K n) : AdelicVector K n ≃+ AdelicVector K n where
  toFun := g.val.mulVec
  invFun := g.inv.mulVec
  map_add' := mulVec_add _
  left_inv x := by rw [mulVec_mulVec,g.inv_val,one_mulVec]
  right_inv x := by rw [mulVec_mulVec,g.val_inv,one_mulVec]

theorem adelicVectorAction_continuous (g : AdelicGL K n) :
    Continuous (adelicVectorAction g) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : AdelicVector K n => ∑ j, g.val i j * x j)
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem adelicVectorAction_measurable (g : AdelicGL K n) :
    MeasurableSet (adelicVectorAction g '' adelicVectorCell K n) := by
  rw [show adelicVectorAction g '' adelicVectorCell K n = (adelicVectorAction g).symm ⁻¹' adelicVectorCell K n from (adelicVectorAction g).toEquiv.image_eq_preimage_symm _]
  exact (adelicVectorAction_continuous g⁻¹).measurable
    (exactCell_product_measurable (Fin n) (additiveAdeleCell_measurable (𝓞 K) K))

theorem adelicVector_blichfeldt (g : AdelicGL K n) (S : Set (AdelicVector K n))
    (hs : MeasurableSet S)
    (h : adelicVectorHaar K n (adelicVectorAction g '' adelicVectorCell K n) < adelicVectorHaar K n S) :
    ∃ a : Fin n → K, a ≠ 0 ∧ ∃ x ∈ S, ∃ y ∈ S, g.val *ᵥ adelicDiagonalVector a = x-y := by
  let Γ := additiveCopies (Fin n) (AdeleRing.principalSubgroup (𝓞 K) K)
  have he : ExactCell Γ (adelicVectorCell K n) :=
    exactCell_product (Fin n) (additive_adele_exact (𝓞 K) K)
  have hl (z : Γ) : ∃ a : Fin n → K, adelicDiagonalVector a = z.val := by
    choose a ha using z.property
    exact ⟨a,funext ha⟩
  have hc : Countable Γ := by
    have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    choose a ha using hl
    exact Function.Injective.countable (f := a) (fun u v huv => Subtype.ext
      ((ha u).symm.trans ((congrArg adelicDiagonalVector huv).trans (ha v))))
  obtain ⟨z,hz,x,hx,y,hy,hh⟩ := additive_blichfeldt (adelicVectorHaar K n) he
    (adelicVectorAction g) (adelicVectorAction_measurable g) hs h
  obtain ⟨a,ha⟩ := hl z
  refine ⟨a,?_,x,hx,y,hy,by rw [ha];exact hh⟩
  intro h₀
  apply hz
  apply Subtype.ext
  rw [← ha,h₀]
  ext i
  exact map_zero _

end
end Matrices
