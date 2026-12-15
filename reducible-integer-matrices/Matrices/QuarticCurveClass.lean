module

public import Matrices.QuarticCurveDet
public import Matrices.QuarticCurveEliminate
public import Matrices.QuarticDependence
public import Matrices.CubicBinaryCount

@[expose] public section

namespace Matrices.Quartic
open Polynomial Matrix Finset
noncomputable section

/-- An elementary integral-point bound in a nonsingular residue class. -/
theorem curve_class {s : ℕ} (hs : 0 < s) {p : ℕ} {x₀ c₀ : ℤ}
    (hp : IsCoprime (54*c₀) (p:ℤ)) (R : ℤ[X]) (hr : R.natDegree = 3)
    {Y : ℝ} (hY : 0 ≤ Y)
    (hb : (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*Y^(s*(2*s+1)) < (p:ℝ)^(s*(2*s-1)))
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, (p:ℤ) ∣ z.1-x₀ ∧ (p:ℤ) ∣ z.2-c₀ ∧
        R.eval z.1 = 27*z.2^2 ∧ |(z.1:ℝ)| ≤ Y^2 ∧ |(z.2:ℝ)| ≤ Y^3) :
    S.card ≤ (2*s+3)*2 := by
  let A : Matrix S (Fin (s+s)) ℤ := Matrix.of fun z => curveRow s z.val.1 z.val.2
  obtain ⟨a,ha,hh⟩ := dependent_samples A (fun f =>
    curve_det_zero hs hp R (fun i => (f i).val) (fun i =>
      let h := hS _ (f i).property
      ⟨h.1,h.2.1,h.2.2.1⟩) hY (fun i => (hS _ (f i).property).2.2.2) hb)
  obtain ⟨G,hG,hg,hz⟩ := curve_eliminate a ha R hr
  let code : S → ↥G.roots.toFinset × Bool := fun z =>
    (⟨z.val.1,Multiset.mem_toFinset.mpr ((mem_roots hG).mpr
      (hz _ _ (hS _ z.property).2.2.1 (hh z)))⟩,decide (0 ≤ z.val.2))
  have hi : Function.Injective code := by
    intro x y he
    have hx : (x.val.1:ℚ) = y.val.1 := congrArg Subtype.val (congrArg Prod.fst he)
    have h₁ : x.val.1 = y.val.1 := Int.cast_injective hx
    have hh' : 0 ≤ x.val.2 ↔ 0 ≤ y.val.2 := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd he
    have h₂ := (hS _ x.property).2.2.1
    rw [h₁,(hS _ y.property).2.2.1] at h₂
    have hu := mul_left_cancel₀ (by decide : (27:ℤ) ≠ 0) h₂
    apply Subtype.ext (Prod.ext h₁ ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h <;> omega
  have hc := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (G.roots.toFinset_card_le.trans ((card_roots' _).trans hg)))

end
end Matrices.Quartic
