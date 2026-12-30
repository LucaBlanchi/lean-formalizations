module

public import Proofs.Geo.Distinct

/-! Separated digits in free and cyclic integral summands. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

abbrev Room (p t h l : ℕ) := Fin (p^(min l (t-h)))

lemma visible {t : ℕ} (x y : Fin (p^l))
    (e : (p:ℤ)^t ∣ (p:ℤ)^h * ((x.val:ℤ)-y.val)) (g : h+l ≤ t) : x = y := by
  have v := (pow_dvd_pow (p:ℤ) g).trans e
  rw [pow_add] at v
  have hp := (Fact.out : p.Prime).pos
  have w : (p:ℤ)^l ∣ (x.val:ℤ)-y.val := (mul_dvd_mul_iff_left (by positivity : (p:ℤ)^h ≠ 0)).mp v
  have z : ((x.val : Mod p l) - y.val) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val:ℤ)-y.val) (p^l)).mpr (by simpa using w)
  have f := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (sub_eq_zero.mp z)
  rwa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,←Fin.ext_iff] at f

omit [Fact p.Prime] in
lemma residue_dvd (a : ℤ) (e : (a : Mod p k) = 0) : (p:ℤ)^k ∣ a := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a (p^k)).mp e

lemma left_digit {t : ℕ} (x y : Room p t h l) (w : Mod p t)
    (e : (p:ℤ)^h • ((x.val : Mod p t)-y.val) = (p:ℤ)^(h+l) • w) : x = y := by
  by_cases q : t ≤ h
  · have u : p^(min l (t-h)) = 1 := by simp [Nat.sub_eq_zero_of_le q]
    exact Fin.ext (by have a := x.isLt;have b := y.isLt;omega)
  let r := min l (t-h)
  let a := (p:ℤ)^h * ((x.val:ℤ)-y.val)
  let b := (p:ℤ)^(h+l) * w.val
  have m : (p:ℤ)^t ∣ a-b := by
    apply residue_dvd
    simp [a,b]
    simpa [zsmul_eq_mul] using sub_eq_zero.mpr e
  have v : (p:ℤ)^(h+r) ∣ a := by
    have d := (pow_dvd_pow (p:ℤ) (show h+r ≤ t by unfold r;omega)).trans m
    exact (dvd_sub_left (dvd_mul_of_dvd_left
      (pow_dvd_pow (p:ℤ) (show h+r ≤ h+l by unfold r;omega)) _ : (p:ℤ)^(h+r) ∣ b)).mp d
  exact visible x y v le_rfl

def rightDigit (p t h l : ℕ) (x : Room p t h l) : Mod p t :=
  (p : Mod p t)^(t-(h+l)) * x.val

omit [Fact p.Prime] in
lemma right_killed {t : ℕ} (x : Room p t h l) :
    (p:ℤ)^(h+l) • rightDigit p t h l x = 0 := by
  have u : (p:Mod p t)^t = 0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  have g : (p:Mod p t)^(h+l+(t-(h+l))) = 0 := by
    have d := pow_dvd_pow (p:Mod p t) (show t ≤ h+l+(t-(h+l)) by omega)
    rwa [u,zero_dvd_iff] at d
  simp only [rightDigit,zsmul_eq_mul,Int.cast_pow,Int.cast_natCast,←mul_assoc,←pow_add,g,zero_mul]

lemma right_digit {t : ℕ} (x y : Room p t h l)
    (e : (p:ℤ)^h • rightDigit p t h l x = (p:ℤ)^h • rightDigit p t h l y) : x = y := by
  by_cases q : t ≤ h
  · have u : p^(min l (t-h)) = 1 := by simp [Nat.sub_eq_zero_of_le q]
    exact Fin.ext (by have a := x.isLt;have b := y.isLt;omega)
  have g : (p:ℤ)^t ∣ (p:ℤ)^(h+(t-(h+l))) * ((x.val:ℤ)-y.val) := by
    apply residue_dvd
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,pow_add,mul_sub,mul_assoc]
    simpa [rightDigit,zsmul_eq_mul] using sub_eq_zero.mpr e
  exact visible x y g (by omega)

end Profile

end CapVolume
