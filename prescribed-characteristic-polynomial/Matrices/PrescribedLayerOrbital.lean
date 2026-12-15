module

public import Matrices.PrescribedLayerMajorant

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory LocalOrder Polynomial
open scoped ENNReal
noncomputable section

variable {p : ℚ[X]} [Fact (Irreducible p)] {n a N : ℕ}

theorem layer_orbital (hm : p.Monic) (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p)
    (e : Fin n ≃ Fin a × FiniteIndex (AdjoinRoot p)) (ha : 0 < a)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hb : ∀ x,rationalCoords e (B *ᵥ x) = AdjoinRoot.root p • rationalCoords e x)
    (hn : n ≤ N) {T : ℝ} (ht : 0 < T)
    {f : LayerGroup n → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ g,f g ≠ 0 → LayerTest B T g) {C : ℝ≥0∞}
    (hc : ∀ g,Representative (orderIndex p) g →
      (∫⁻ h,f (g * layerAction e h) ∂canonicalAdelicHaar (AdjoinRoot p) a) ≤
        adelicSqrtDiscr (AdjoinRoot p)^(a^2) * C) :
    (∫⁻ g,f g ∂layerHaar n) ≤ cost N p.natDegree *
      ENNReal.ofReal T ^ (a^2*p.natDegree.choose 2) *
        ((orderIndex p).divisors.card : ℝ≥0∞)^localExponent N * C := by
  let k := p.natDegree-1
  have hk : p.natDegree = k+1 := Nat.succ_pred_eq_of_pos
    (Fact.out : Irreducible p).natDegree_pos |>.symm
  obtain ⟨P,hP,h⟩ := rootOrder hm hk hi
  have hd : finrank ℚ (AdjoinRoot p) = p.natDegree :=
    (AdjoinRoot.powerBasis hm.ne_zero).finrank
  have hn' : a*(k+1) ≤ N := by
    have he := Fintype.card_congr e
    change Fintype.card (Fin n) = Fintype.card (Fin a × Fin (finrank ℚ (AdjoinRoot p))) at he
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hd,hk] at he
    exact he.ge.trans hn
  have hc' : ∀ g,Representative P.R.toAddSubgroup.index g →
      (∫⁻ h,f (g * layerAction e h) ∂canonicalAdelicHaar (AdjoinRoot p) a) ≤
        adelicSqrtDiscr (AdjoinRoot p)^(a^2) * C := by rw [h];exact hc
  refine (layer_majorant e P (AdjoinRoot.powerBasis hm.ne_zero) hP ha hb hn hn' ht hf hs hc').trans_eq ?_
  rw [h,hd,← orbit_cancel hm hi N a T]
  ac_rfl

end
end Matrices.Prescribed
