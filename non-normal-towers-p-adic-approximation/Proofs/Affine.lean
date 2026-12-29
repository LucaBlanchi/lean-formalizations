module

public import Proofs.Fraction

@[expose] public noncomputable section

namespace NonNormalTower.Mapping

variable {A p : ℕ} [hp : Fact p.Prime] (n : ℕ)

def translations (m : ℕ) : Multiplicative ℤ →* Equiv.Perm (ZMod m) where
  toFun z := Equiv.addLeft ((Multiplicative.toAdd z : ℤ) : ZMod m)
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp

def dilation (n : ℕ) (hc : p.Coprime A) : Equiv.Perm (ZMod (p^n)) :=
  (ZMod.unitOfCoprime A (hc.symm.pow_right n)).mulLeft

omit hp
lemma dilation_apply (hc : p.Coprime A) (y : ZMod (p^n)) :
    dilation n hc y = (A : ZMod (p^n))*y := rfl

def images (n : ℕ) (hc : p.Coprime A) (b : Bool) : Equiv.Perm (ZMod (p^n)) :=
  if b then dilation n hc else translations _ (Multiplicative.ofAdd 1)

lemma tx (hc : p.Coprime A) :
    ∀ r ∈ rels A, FreeGroup.lift (images n hc) r = 1 := by
  rintro r (rfl : r = _)
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_pow,FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of,images,images,ite_eq_left (show true = true from rfl),ite_eq_right (show false ≠ true by decide),← map_pow]
  ext y
  simp [translations,dilation_apply,mul_add,add_comm]

def affine (n : ℕ) (hc : p.Coprime A) : Motion (Bg A) (ZMod (p^n)) :=
  PresentedGroup.toGroup (tx n hc)

lemma affine_x (hc : p.Coprime A) (z : ℤ) (y : ZMod (p^n)) :
    affine n hc (x A^z) y = z+y := by
  rw [map_zpow,x,affine,PresentedGroup.toGroup.of,images,ite_eq_right (show false ≠ true by decide),← map_zpow]
  simp [translations]

lemma affine_t (hc : p.Coprime A) (j : ℕ) (y : ZMod (p^n)) :
    affine n hc (t A^j) y = (A : ZMod (p^n))^j*y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih,pow_succ',mul_assoc]
    rw [t,affine,PresentedGroup.toGroup.of,images,ite_eq_left (show true = true from rfl),dilation_apply]

include hp
lemma affine_shape (ha : A ≡ 1 [MOD p]) (hc : p.Coprime A) (g : Bg A) :
    ∃ (a b : ZMod (p^n)), a^(p^n) = 1 ∧ ∀ y, affine n hc g y = a*y+b := by
  obtain ⟨i,j,z,rfl⟩ := fraction g
  let U := ZMod.unitOfCoprime A (hc.symm.pow_right n)
  have he : (A : ZMod (p^n))^(p^n) = 1 := by
    have hh := (principal_exponent ha n).of_dvd (pow_dvd_pow p n.le_succ)
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at hh
    exact hh
  refine ⟨(↑U⁻¹ : ZMod (p^n))^i*A^j,(↑U⁻¹ : ZMod (p^n))^i*z,?_,?_⟩
  · rw [mul_pow,pow_right_comm _ i, pow_right_comm _ j,he,one_pow,mul_one]
    rw [show (↑U⁻¹ : ZMod (p^n))^(p^n) = 1 from ?_,one_pow]
    exact (by
      have hv : U^(p^n) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he)
      rw [← Units.val_pow_eq_pow_val,inv_pow,hv,inv_one]; rfl)
  · intro y
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,affine_t,affine_x,map_inv]
    apply (affine n hc (t A^i)).injective
    rw [show ∀ x, (affine n hc (t A^i)) ((affine n hc (t A^i))⁻¹ x) = x from fun x => by simp,affine_t]
    simp only [mul_add,← mul_assoc]
    have hc' : (A : ZMod (p^n))^i*(↑U⁻¹ : ZMod (p^n))^i = 1 := by
      rw [← mul_pow, show (A : ZMod (p^n))*↑U⁻¹ = 1 from Units.mul_inv U, one_pow]
    rw [hc',one_mul,one_mul,add_comm]

end NonNormalTower.Mapping
