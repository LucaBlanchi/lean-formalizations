module

public import Proofs.Geo.Least

/-! Change of coefficients for singular chains and the explicit generators. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {B : Type} [CommRing B] (φ : A →+* B)

def coeff : Sc A X n →+ Sc B X n := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

@[simp] lemma coeff_apply (z : Sc A X n) (x : Sing X n) : coeff φ z x = φ (z x) := rfl

@[simp] lemma coeff_cell (x : Sing X n) : coeff φ (cell x) = cell x := by
  ext y
  by_cases e : x = y <;> simp [cell,e]

lemma coeff_smul (a : A) (z : Sc A X n) : coeff φ (a • z) = φ a • coeff φ z := by
  ext x
  simp [smul_eq_mul]

lemma coeff_map (z : Sc A X n) (f : Sc A X n →ₗ[A] Sc A Y m)
    (g : Sc B X n →ₗ[B] Sc B Y m) (t : ∀ x, coeff φ (f (cell x)) = g (cell x)) :
    coeff φ (f z) = g (coeff φ z) := by
  have e : z = ∑ x ∈ z.support, z x • cell x := by simp [cell];exact (Finsupp.sum_single z).symm
  rw [e]
  simp only [map_sum,map_smul,coeff_smul,t,coeff_cell]

lemma coeff_bd (z : Sc A X (n+1)) : coeff φ (bd z) = bd (coeff φ z) := by
  apply coeff_map
  intro x
  simp only [bd_cell,map_sum,coeff_smul,map_pow,map_neg,map_one,coeff_cell]

lemma coeff_fills {z : Sc A X n} (e : Fills Set.univ z) : Fills Set.univ (coeff φ z) := by
  obtain ⟨a,_,rfl⟩ := e
  exact ⟨_,inside_univ _,(coeff_bd φ a).symm⟩

lemma coeff_push (f : C(X,Y)) (z : Sc A X n) : coeff φ (push f z) = push f (coeff φ z) := by
  apply coeff_map
  intro x
  simp

lemma coeff_cone (H : Contraction U) (z : Sc A X n) :
    coeff φ (H.cone z) = H.cone (coeff φ z) := by
  apply coeff_map
  intro x
  rw [Contraction.cone,applyCell_cell,Contraction.cone,applyCell_cell]
  split <;> simp

lemma coeff_arc (h : Allowed N r) (q : 2*j+1 < N) (z : Sc A (Sphere N) n) :
    coeff φ (arc h q z) = arc h q (coeff φ z) := by
  simp only [arc,LinearMap.comp_apply,coeff_cone,shift,coeff_push]

lemma coeff_globe (h : Allowed N r) (k : ℕ) :
    coeff φ (globe h k) = globe h k := by
  induction k with
  | zero => simp [globe_zero,seed]
  | succ k ih =>
    rw [globe,globe]
    split
    · simp only [total,LinearMap.sum_apply,map_sum,shift,coeff_push,coeff_arc,ih]
    simp

lemma coeff_oddClass (r : ℕ) [NeZero r] (k : ℕ) :
    coeff φ (oddClass r k) = oddClass r k := by
  simp only [oddClass,lower,coeff_push,sector,packet,sweep,map_sum,shift,coeff_arc,coeff_globe]

lemma pair_coeff (f : Word (ZMod r) → B) (z : Sc A (Lens h) (n+1)) :
    pair h n f (coeff φ z) = ∑ x ∈ z.support, φ (z x) * f (read x) := by
  have e : z = ∑ x ∈ z.support, z x • cell x := by simp [cell];exact (Finsupp.sum_single z).symm
  conv_lhs => rw [e]
  simp only [map_sum,coeff_smul,coeff_cell,map_smul,pair_cell,smul_eq_mul]

end CyclicBar.Geo
