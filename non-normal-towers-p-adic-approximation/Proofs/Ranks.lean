module

public import Proofs.Torsion
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Mapping

variable {p : ℕ} [hp : Fact p.Prime] {Y : Type} [Finite Y]

lemma away_integer (p : ℕ) [h : Fact p.Prime] : Nat.card (Away p ℤ) = 1 := by
  let z : Away p ℤ := ⟨0,1,Nat.coprime_one_left p,by simp⟩
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩,⟨z⟩⟩
  have hz (v : Away p ℤ) : v.val = 0 := by
    obtain ⟨m,hm,hv⟩ := v.property
    have hm' : m ≠ 0 := by
      intro he
      simp [he, h.out.ne_one] at hm
    rw [nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hm')
  exact Subtype.ext ((hz x).trans (hz y).symm)

lemma rank_free_finite (M N : Type) [AddCommGroup M] [AddCommGroup N] [Finite N] :
    Module.finrank ℤ (M × N) = Module.finrank ℤ M := by
  let f := LinearMap.fst ℤ M N
  have hs : Function.Surjective f := fun m => ⟨(m,0),rfl⟩
  have h : f.ker ≤ Submodule.torsion ℤ (M × N) := by
    rintro ⟨m,n⟩ (hm : m = 0)
    subst m
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨(addOrderOf n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩,?_⟩
    · exact_mod_cast (addOrderOf_pos n).ne'
    · change (addOrderOf n : ℤ) • ((0:M),n) = 0
      rw [natCast_zsmul]
      simp [addOrderOf_nsmul_eq_zero]
  rw [← finrank_quotient_eq_of_le_torsion h]
  exact (f.quotKerEquivOfSurjective hs).finrank_eq

def torusEquiv {α : Motion (Bg 1) Y} (h : HasPOrders p α) :
    Cellular α ≃+ (Orbits α → ℤ) :=
  (diagonal h (Nat.coprime_one_right _) Nat.zero_lt_one).trans
    (AddEquiv.piCongrRight fun u => (by
      change ZMod (1^period p α u - 1) ≃+ ℤ
      rw [one_pow,Nat.sub_self]
      exact AddEquiv.refl _))

lemma torus_torsion {α : Motion (Bg 1) Y} (h : HasPOrders p α) :
    Nat.card (Away p (Cellular α)) = 1 := by
  let := Fintype.ofFinite (Orbits α)
  rw [Nat.card_congr (awayEquiv p (torusEquiv h)),away_pi]
  simp [away_integer]

lemma torus_rank {α : Motion (Bg 1) Y} (h : HasPOrders p α) :
    Module.finrank ℤ (Cellular α) = Nat.card (Orbits α) := by
  let := Fintype.ofFinite (Orbits α)
  rw [(torusEquiv h).toIntLinearEquiv.finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

lemma degree_gt (p : ℕ) [h : Fact p.Prime] (b : Bool) : 1 < degree p b := by
  have he : 0 < seed p b := by unfold seed; split_ifs <;> omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (pow_pos h.out.pos _) he)

lemma degree_prime (p : ℕ) (b : Bool) : p.Coprime (degree p b) := by
  unfold degree
  have e : depth p = (depth p-1)+1 := by unfold depth; split <;> omega
  rw [e,pow_succ',mul_assoc]
  simp

lemma mapping_finite {b : Bool} {α : Motion (Bg (degree p b)) Y} (h : HasPOrders p α) :
    Finite (Cellular α) := by
  have : ∀ u, NeZero (modulus p α u) := fun u =>
    ⟨(Nat.sub_pos_of_lt (one_lt_pow₀ (degree_gt p b) (NeZero.ne (period p α u)))).ne'⟩
  exact (diagonal h (degree_prime p b) (degree_gt p b).le).toEquiv.finite_iff.mpr inferInstance

lemma mapping_torsion {b : Bool} {α : Motion (Bg (degree p b)) Y} (h : HasPOrders p α) :
    Nat.card (Away p (Cellular α)) = contribution p b (stable _) α := by
  let := Fintype.ofFinite (Orbits α)
  let e := diagonal h (degree_prime p b) (degree_gt p b).le
  rw [Nat.card_congr (awayEquiv p e),away_pi]
  apply Finset.prod_congr rfl
  intro u _
  let k := rank p (stable _) α u.out
  have ht : (unitPart p b k).Coprime p := by
    rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd]
    intro hd
    exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((principal p b k).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have he : modulus p α u = p^(depth p+k)*unitPart p b k := by
    rw [modulus,period,exact_power,Nat.add_sub_cancel_left]
  change Nat.card (Away p (ZMod (modulus p α u))) = _
  rw [he,away_cyclic ht]

end NonNormalTower
