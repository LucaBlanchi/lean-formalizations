module

public import Matrices.BinarySaturation
public import Matrices.RationalHeightLower

@[expose] public section


namespace Matrices
open Submodule Module Finset
noncomputable section
variable {n : ℕ}

theorem rationalPlanes_finite (n : ℕ) (X : ℝ) :
    {W : RationalPlane n | rationalHeight W.val ≤ X}.Finite := by
  classical
  let s := (binaryLattices n X).image latticePlane
  refine (s.finite_toSet.preimage (f := fun W : RationalPlane n => W.val)
    Subtype.val_injective.injOn).subset ?_
  intro W h
  have hh : binarySpan (hermitePair W 1 1 0) ∈ binaryLattices n X := by
    rw [hermitePair_mem_iff W (by decide) (by decide)]
    simpa using (show rationalHeight W.val ≤ X from h)
  exact Finset.mem_image.mpr ⟨_,hh,hermitePair_plane W (by decide) (by decide) 0⟩

def rationalPlanes (n : ℕ) (X : ℝ) : Finset (RationalPlane n) :=
  (rationalPlanes_finite n X).toFinset

@[simp] theorem mem_rationalPlanes {W : RationalPlane n} {X : ℝ} :
    W ∈ rationalPlanes n X ↔ rationalHeight W.val ≤ X := Set.Finite.mem_toFinset _

abbrev HermiteIndex (n : ℕ) := Σ a : ℕ, Σ _ : ℕ, RationalPlane n × Fin a

def hermiteIndices (n : ℕ) (X : ℝ) : Finset (HermiteIndex n) :=
  (Icc 1 ⌊X⌋₊).sigma fun a => (Icc 1 ⌊X⌋₊).sigma fun b =>
    (rationalPlanes n (X / ((a:ℝ)*b))) ×ˢ univ

def hermiteSpan (p : HermiteIndex n) : PlaneLattice n :=
  binarySpan (hermitePair p.2.2.1 p.1 p.2.1 p.2.2.2)

theorem mem_hermiteIndices {a b : ℕ} {W : RationalPlane n} {c : Fin a} {X : ℝ} :
    (⟨a,b,W,c⟩ : HermiteIndex n) ∈ hermiteIndices n X ↔
      0 < a ∧ 0 < b ∧ binarySpan (hermitePair W a b c) ∈ binaryLattices n X := by
  simp only [hermiteIndices,Finset.mem_sigma,Finset.mem_product,Finset.mem_univ,and_true,
    Finset.mem_Icc,mem_rationalPlanes]
  constructor
  · rintro ⟨⟨ha,_⟩,⟨hb,_⟩,hh⟩
    exact ⟨ha,hb,(hermitePair_mem_iff W ha hb c X).mpr hh⟩
  · rintro ⟨ha,hb,hh⟩
    rw [hermitePair_mem_iff W ha hb c X] at hh
    have hu := (le_div_iff₀ (show (0:ℝ) < a*b by positivity)).mp hh
    have he := (le_mul_of_one_le_left (show (0:ℝ) ≤ a*b by positivity)
      (one_le_rationalHeight W.val)).trans hu
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨⟨ha,Nat.le_floor ((le_mul_of_one_le_right (by positivity) hb').trans he)⟩,
      ⟨hb,Nat.le_floor ((le_mul_of_one_le_left (by positivity) ha').trans he)⟩,hh⟩

def primitiveWeight (w : Submodule ℚ (Fin n → ℚ) → ℝ) (X : ℝ) :=
  ∑ W ∈ rationalPlanes n X, w W.val

def latticeWeight (w : Submodule ℚ (Fin n → ℚ) → ℝ) (X : ℝ) :=
  ∑ L ∈ binaryLattices n X, w (latticePlane L)

theorem binary_saturation_sum (w : Submodule ℚ (Fin n → ℚ) → ℝ) (X : ℝ) :
    latticeWeight w X = ∑ a ∈ Icc 1 ⌊X⌋₊, ∑ b ∈ Icc 1 ⌊X⌋₊,
      (a:ℝ) * primitiveWeight w (X / ((a:ℝ)*b)) := by
  classical
  have he : (∑ p ∈ hermiteIndices n X, w p.2.2.1.val) = latticeWeight w X := by
    unfold latticeWeight
    apply Finset.sum_bij (fun p _ => hermiteSpan p)
    · rintro ⟨a,b,W,c⟩ h
      exact (mem_hermiteIndices.mp h).2.2
    · rintro ⟨a,b,W,c⟩ h ⟨a',b',W',c'⟩ h' he
      obtain ⟨ha,hb,_⟩ := mem_hermiteIndices.mp h
      obtain ⟨ha',hb',_⟩ := mem_hermiteIndices.mp h'
      have hw : W = W' := Subtype.ext ((hermitePair_plane W ha hb c).symm.trans
        ((congrArg latticePlane he).trans (hermitePair_plane W' ha' hb' c')))
      subst W'
      obtain ⟨rfl,rfl,hc⟩ := (primitivePair_spec W).1.hermite_unique (c := c) (c' := c') hb hb' he
      rw [Fin.ext hc]
    · intro L h
      obtain ⟨W,a,b,ha,hb,c,rfl⟩ := binaryLattices_exhaust h
      exact ⟨⟨a,b,W,c⟩,mem_hermiteIndices.mpr ⟨ha,hb,h⟩,rfl⟩
    · rintro ⟨a,b,W,c⟩ h
      obtain ⟨ha,hb,_⟩ := mem_hermiteIndices.mp h
      exact congrArg w (hermitePair_plane W ha hb c).symm
  rw [← he,hermiteIndices,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_product,primitiveWeight,Finset.mul_sum]
  simp

end
end Matrices
