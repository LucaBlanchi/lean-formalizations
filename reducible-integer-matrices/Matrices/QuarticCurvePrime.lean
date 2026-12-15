module

public import Matrices.QuarticCurveClass
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

def pointResidue (p : ℕ) (z : ℤ × ℤ) : ZMod p × ZMod p := (z.1,z.2)

theorem residue_count {p : ℕ} (hp : p.Prime) (hp' : 54 < p) (R : ℤ[X]) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, R.eval z.1 = 27*z.2^2) : (S.image (pointResidue p)).card ≤ p*2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let U := S.image (pointResidue p)
  have he (z) (hz : z ∈ U) :
      (R.map (Int.castRingHom (ZMod p))).eval z.1 = 27*z.2^2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    change (R.map (Int.castRingHom (ZMod p))).eval (Int.castRingHom _ x.1) = _
    rw [eval_map_apply,hS _ hx]
    simp [pointResidue]
  have hn : (27 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 27 p).not.mpr (Nat.not_dvd_of_pos_of_lt
      (show 0 < 27 by decide) (by omega))
    norm_num at hh
    exact hh
  suffices h : U.card ≤ (univ : Finset (ZMod p)).card*2 by simpa [U,ZMod.card] using h
  refine BinaryNorm.fiber_card_le U univ Prod.fst (fun x _ => mem_univ _) 2 ?_
  intro x _
  let V := U.filter fun z => z.1 = x
  obtain h|⟨y,hy⟩ := V.eq_empty_or_nonempty
  · change V.card ≤ _;simp [h]
  have hv : V ⊆ {y,(x,-y.2)} := by
    intro w hw
    obtain ⟨hw',hx⟩ := mem_filter.mp hw
    obtain ⟨hy',hyx⟩ := mem_filter.mp hy
    have hh := he _ hw'
    rw [hx,← hyx,he y hy'] at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hn hh) with ht|ht
    · exact mem_insert.mpr (Or.inl (Prod.ext (hx.trans hyx.symm) ht.symm))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext hx (by
        rw [show (x,-y.2).2 = -y.2 from rfl,ht,neg_neg]))))
  exact (card_le_card hv).trans ((card_insert_le _ _).trans (by simp))

theorem curve_prime {s : ℕ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) (hp' : 54 < p)
    (R : ℤ[X]) (hr : R.natDegree = 3) {Y : ℝ} (hY : 0 ≤ Y)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)))
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, R.eval z.1 = 27*z.2^2 ∧
        |(z.1:ℝ)| ≤ Y^2 ∧ |(z.2:ℝ)| ≤ Y^3) :
    (S.filter fun z => ¬(p:ℤ) ∣ z.2).card ≤ p*2*((2*s+3)*2) := by
  let V := S.filter fun z => ¬(p:ℤ) ∣ z.2
  let f := pointResidue p
  refine le_trans (BinaryNorm.fiber_card_le V (V.image f) f
    (fun z hz => mem_image_of_mem f hz) ((2*s+3)*2) ?_)
    (Nat.mul_le_mul_right _ (residue_count hp hp' R V (fun z hz => (hS z (mem_filter.mp hz).1).1)))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hn : ¬ (p:ℤ) ∣ 54 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 54) hp'
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime (54*x.2) (p:ℤ) :=
    ((hpi.irreducible.isCoprime_or_dvd _).resolve_right (fun h =>
      (hpi.dvd_or_dvd h).elim hn (mem_filter.mp hx).2)).symm
  apply curve_class hs (x₀:=x.1) hc R hr hY hb
  intro u hu
  obtain ⟨hu',he⟩ := mem_filter.mp hu
  exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst he.symm),
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd he.symm),
    hS _ (mem_filter.mp hu').1⟩

end
end Matrices.Quartic
