module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Mapping tori for a prescribed depth. Multiplication by a primitive
root gives the integer matrix after choosing a basis and lifting entries. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Matrix

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

def sizeAt (p ℓ d : ℕ) := orderOf (ℓ : ZMod (p^(d+1)))

lemma field_unit (ne : ℓ ≠ p) (d : ℕ) :
    0 < sizeAt p ℓ d ∧ p^(d+1) ∣ ℓ^(sizeAt p ℓ d) - 1 := by
  have co : ℓ.Coprime p := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr ne
  have u := (ZMod.isUnit_iff_coprime ℓ (p^(d+1))).mpr (co.pow_right _)
  have e := pow_orderOf_eq_one (ℓ : ZMod (p^(d+1)))
  rw [←Nat.cast_pow,←Nat.cast_one (R:= ZMod (p^(d+1))),ZMod.natCast_eq_natCast_iff] at e
  exact ⟨u.isOfFinOrder.orderOf_pos,(Nat.modEq_iff_dvd'
    (one_le_pow₀ (Fact.out : ℓ.Prime).pos)).mp e.symm⟩

lemma prescribed_root (ne : ℓ ≠ p) (d : ℕ) :
    ∃ ω : GaloisField ℓ (sizeAt p ℓ d), orderOf ω = p^(d+1) := by
  obtain ⟨pos,dv⟩ := field_unit ne d
  let L := GaloisField ℓ (sizeAt p ℓ d)
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Lˣ)
  have div : p^(d+1) ∣ orderOf g := by
    rw [hg,Nat.card_units,GaloisField.card ℓ _ pos.ne']
    exact dv
  refine ⟨↑(g^(orderOf g / p^(d+1))),?_⟩
  rw [orderOf_units,orderOf_pow_orderOf_div (orderOf_pos g).ne' div]

def reduceMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod ℓ) := M.map (Int.castRingHom _)

def nullity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :=
  finrank (ZMod ℓ) (LinearMap.ker ((reduceMatrix M ℓ ^ m).mulVecLin - 1))

theorem sharp_field_proof (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      ∀ n : ℕ, nullity M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0 := by
  let D := sizeAt p ℓ d
  let L := GaloisField ℓ D
  obtain ⟨ω,hω⟩ := prescribed_root ne d
  have dim : finrank (ZMod ℓ) L = D := GaloisField.finrank ℓ (field_unit ne d).1.ne'
  let b := finBasisOfFinrankEq (ZMod ℓ) L dim
  let f := Algebra.lmul (ZMod ℓ) L
  let T := LinearMap.toMatrix b b (f ω)
  let M := T.map fun x => (x.val:ℤ)
  have red : reduceMatrix M ℓ = T := by
    ext i j
    change (↑((T i j).val:ℤ) : ZMod ℓ) = T i j
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨M,fun n => ?_⟩
  rw [nullity,red,show T = _ from rfl,LinearMap.toMatrix_pow,←map_pow]
  split
  next h =>
    have e : ω^(p^n) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hω ▸ pow_dvd_pow p h)
    rw [e,map_one,LinearMap.toMatrix_one]
    have e1 : (1 : Matrix (Fin D) (Fin D) (ZMod ℓ)).mulVecLin = 1 := by
      apply LinearMap.ext; intro z; rw [Matrix.mulVecLin_apply,Matrix.one_mulVec]; rfl
    rw [e1,sub_self,LinearMap.ker_zero,finrank_top,finrank_pi,Fintype.card_fin]
  next h =>
    have e : ω^(p^n) ≠ 1 := by
      intro eq
      have dv := orderOf_dvd_iff_pow_eq_one.mpr eq
      rw [hω] at dv
      exact (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (show n < d+1 by omega)).not_ge
        (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) dv)
    suffices LinearMap.ker ((LinearMap.toMatrix b b (f (ω^(p^n)))).mulVecLin - 1) = ⊥ by
      rw [this];simp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := b.equivFun.surjective z
    rw [LinearMap.sub_apply,sub_eq_zero,Module.End.one_apply,Matrix.mulVecLin_apply] at hz
    have hz' : ω^(p^n)*x = x := b.equivFun.injective
      ((LinearMap.toMatrix_mulVec_repr b b (f (ω^(p^n))) x).symm.trans hz)
    have hx : x = 0 := by
      by_contra h'
      exact e (mul_right_cancel₀ h' (hz'.trans (one_mul x).symm))
    rw [hx,map_zero]

end NonNormalTower
