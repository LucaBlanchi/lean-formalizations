module

public import Proofs.WedgeChange

/-! The torsion retained on inverting p. No finite generation hypothesis
is needed for this identification. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B]

def additiveTorsion (B : Type) [AddCommGroup B] := {x : B // ∃ n : ℕ, n ≠ 0 ∧ n • x = 0}

lemma scalar_bezout {m n : ℕ} (co : m.Coprime n) {x : A} (killed : n • x = 0) :
    m.gcdA n • (m • x) = x := by
  have h := Nat.gcd_eq_gcd_ab m n
  rw [co.gcd_eq_one,Nat.cast_one] at h
  calc
    _ = ((m:ℤ)*m.gcdA n + (n:ℤ)*m.gcdB n) • x := by
      rw [add_smul,mul_comm (m:ℤ),mul_comm (n:ℤ),mul_smul,mul_smul,
        Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,killed,smul_zero,add_zero]
    _ = x := by rw [←h,one_smul]

variable (f : A →ₗ[ℤ] B) [loc : IsLocalizedModule (.powers (p:ℤ)) f]

include loc in
omit hp in
lemma kernel_powers {x : A} (hx : f x = 0) : ∃ k : ℕ, p^k • x = 0 := by
  obtain ⟨⟨_,k,rfl⟩,he⟩ := (IsLocalizedModule.eq_zero_iff (.powers (p:ℤ)) f).mp hx
  refine ⟨k,?_⟩
  change (p:ℤ)^k • x = 0 at he
  rwa [←Nat.cast_pow,Nat.cast_smul_eq_nsmul] at he

include loc in
lemma prime_to (y : additiveTorsion B) : ∃ n : ℕ, n.Coprime p ∧ n • y.val = 0 := by
  obtain ⟨n,hn,he⟩ := y.property
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  refine ⟨m,(hp.out.coprime_iff_not_dvd.mpr hm).symm,?_⟩
  apply IsLocalizedModule.smul_injective f (⟨(p:ℤ)^k,k,rfl⟩ : Submonoid.powers (p:ℤ))
  change (p:ℤ)^k • (m • y.val) = (p:ℤ)^k • (0:B)
  rw [←Nat.cast_pow,Nat.cast_smul_eq_nsmul,smul_zero,←mul_smul,he]

include loc in
omit hp in
lemma lift_powers (y : B) : ∃ (k : ℕ) (x : A), f x = p^k • y := by
  obtain ⟨⟨x,_,k,rfl⟩,he⟩ := IsLocalizedModule.surj (.powers (p:ℤ)) f y
  refine ⟨k,x,?_⟩
  change (p:ℤ)^k • y = f x at he
  rwa [←Nat.cast_pow,Nat.cast_smul_eq_nsmul,eq_comm] at he

include loc in
lemma retained : Nat.card (additiveTorsion B) = Nat.card (Away p A) := by
  symm
  apply Nat.card_congr
  have good (x : Away p A) : ∃ n : ℕ, n ≠ 0 ∧ n • f x.val = 0 := by
    obtain ⟨n,hn,he⟩ := x.property
    refine ⟨n,fun h => hp.out.ne_one (by simpa [h] using hn),?_⟩
    rw [←map_nsmul,he,map_zero]
  apply Equiv.ofBijective (fun x : Away p A => (⟨f x.val,good x⟩ : additiveTorsion B))
  constructor
  · intro x y he
    have e : f x.val = f y.val := congrArg Subtype.val he
    obtain ⟨m,hm,hx⟩ := x.property
    obtain ⟨n,hn,hy⟩ := y.property
    obtain ⟨k,hk⟩ := kernel_powers (p:=p) f (x:=x.val-y.val) (by rw [map_sub,e,sub_self])
    have kill : (m*n) • (x.val-y.val) = 0 := by
      rw [smul_sub,mul_comm m n,mul_smul,hx,smul_zero,mul_comm n m,mul_smul,hy,smul_zero,sub_zero]
    have lift := scalar_bezout ((hm.mul_left hn).symm.pow_left k) kill
    rw [hk,smul_zero] at lift
    exact Subtype.ext (sub_eq_zero.mp lift.symm)
  · intro y
    obtain ⟨n,co,kill⟩ := prime_to (p:=p) f y
    obtain ⟨k,x,hx⟩ := lift_powers (p:=p) f y.val
    obtain ⟨j,hj⟩ := kernel_powers (p:=p) f (x:=n • x)
      (by rw [map_nsmul,hx,smul_comm,kill,smul_zero])
    let r := (p^(j+k)).gcdA n
    refine ⟨⟨r • (p^j • x),n,co,?_⟩,Subtype.ext ?_⟩
    · rw [smul_comm n r,smul_comm n (p^j),hj,smul_zero]
    · change f (r • (p^j • x)) = y.val
      rw [map_zsmul,map_nsmul,hx,←mul_smul,←pow_add]
      exact scalar_bezout (co.symm.pow_left _) kill

theorem torsion_change {H : Subgroup (G p)} (ho : Open H) :
    Nat.card (additiveTorsion (HtwoR (Localization (Submonoid.powers (p:ℤ))) p H)) = T p H := by
  have reg : Submonoid.powers (p:ℤ) ≤ (ℤ)⁰ := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have intloc : ∀ a : Algebra ℤ (Localization (Submonoid.powers (p:ℤ))),
      @IsLocalization ℤ _ (Submonoid.powers (p:ℤ)) (Localization (Submonoid.powers (p:ℤ))) _ a := by
    intro a
    convert Localization.isLocalization (M:=Submonoid.powers (p:ℤ)) using 1
    exact Subsingleton.elim _ _
  have := @change_local p _ H (Localization (Submonoid.powers (p:ℤ))) _ _ (intloc _) reg ho
  exact retained (changeCoeff (Localization (Submonoid.powers (p:ℤ))) p H)

end NonNormalTower
