module

public import Matrices.PrescribedHeightComparison
public import Matrices.PrescribedWindowLower

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r n : ℕ} (m : Fin r → ℕ)
    (γ : GL (Fin (∑ i,m i)) ℤ)

theorem translatedFlag_integral (g : Layers m) (u : blockUnipotent m RatA)
    (hw : smallAmbient n (parAmbient m g u * ambientPrincipal _ (translatedFlag m γ)⁻¹))
    (i : Fin r) :
    (g i).2 ∈ IntegralFiniteGL ℚ (m i) := by
  let Q := ambientPrincipal _ (translatedFlag m γ)
  let P := parAmbient m g u
  let Z := glReindex (orderedBlockIndex m).symm γ
  have he : IntegralEntries Q.2.val := by
    intro i j
    change algebraMap ℚ (FinRing ℚ) (Z.val i j) ∈ finInt ℚ
    rw [map_intCast]
    exact ⟨Z.val i j,map_intCast _ _⟩
  have hi : IntegralEntries Q.2.inv := by
    intro i j
    change algebraMap ℚ (FinRing ℚ) (Z.inv i j) ∈ finInt ℚ
    rw [map_intCast]
    exact ⟨Z.inv i j,map_intCast _ _⟩
  rw [map_inv] at hw
  change smallAmbient n (P * Q⁻¹) at hw
  have hp := hw.2.1.mul he
  have hp' := hi.mul hw.2.2
  change IntegralEntries (P.2.val * Q.2.inv * Q.2.val) at hp
  change IntegralEntries (Q.2.inv * (Q.2.val * P.2.inv)) at hp'
  rw [Matrix.mul_assoc,Q.2.inv_val,Matrix.mul_one] at hp
  rw [← Matrix.mul_assoc,Q.2.inv_val,Matrix.one_mul] at hp'
  have h : unpackBlock P.2.val i i = (g i).2.val :=
    (data_par m (fun i => (g i).2) (unipotentMap m ratFinite u)).2 i
  have h' : unpackBlock P.2.inv i i = (g i).2.inv :=
    (data_inv_par m (fun i => (g i).2) (unipotentMap m ratFinite u)).2 i
  constructor
  · apply (finiteIntegral_entries (g i).2.val).mpr
    rw [← h]
    exact fun a b => hp ⟨i,a⟩ ⟨i,b⟩
  apply (finiteIntegral_entries (g i).2.inv).mpr
  rw [← h']
  exact fun a b => hp' ⟨i,a⟩ ⟨i,b⟩

theorem translatedFlag_height (g : Layers m) (u : blockUnipotent m RatA)
    (hw : smallAmbient n (parAmbient m g u * ambientPrincipal _ (translatedFlag m γ)⁻¹))
    (W : ℕ → RatSpace (∑ i,m i)) (had : HasFlagColumns m γ W) {D : ℝ}
    (hd : ∀ a,1 ≤ rationalHeight (W a) ∧ rationalHeight (W a) ≤ D)
    (i : Fin r) (hi : m i ≤ n) :
    (ENNReal.ofReal (detCost n * D))⁻¹ ≤ layerVolume (g i) ∧
    layerVolume (g i) ≤ ENNReal.ofReal (detCost n * D) := by
  rw [layerVolume_integral _ (translatedFlag_integral m γ g u hw i)]
  rw [map_inv] at hw
  let P := (parAmbient m g u).1
  have hp : BlockData m P.val (fun i => (g i).1.val) :=
    data_par m (fun i => (g i).1) (unipotentMap m ratArch u)
  have he := translatedFlag_bounds m γ (n:=n) (P:=P) hp.1 hw.1 i hi
  rw [hp.2 i] at he
  have hh := qrIntegralFlag_ratio m γ W had i
  have hc : 0 ≤ detCost n := by unfold detCost; positivity
  constructor
  · have hb : 1 ≤ detCost n * D * |(g i).1.val.det| := by
      apply (hd (i.val+1)).1.trans
      rw [← hh,mul_comm (detCost n),mul_assoc]
      exact mul_le_mul (hd i.val).2 he.2 (abs_nonneg _) (one_pos.le.trans
        ((hd i.val).1.trans (hd i.val).2))
    have ha := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (mul_nonneg hc (one_pos.le.trans
        ((hd i.val).1.trans (hd i.val).2)))] at ha
    have hz : ENNReal.ofReal (detCost n * D) ≠ 0 := by
      intro hx
      rw [hx,zero_mul] at ha
      exact one_pos.not_ge ha
    rw [← one_div,ENNReal.div_le_iff hz ENNReal.ofReal_ne_top,mul_comm]
    exact ha
  apply ENNReal.ofReal_le_ofReal
  apply he.1.trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans _ (hd (i.val+1)).2
  rw [← hh]
  exact le_mul_of_one_le_left (abs_nonneg _) (hd i.val).1

end
end Matrices.Prescribed
