module

/-
Adapted from Formal Papers, RestrictedInvertibility.lean, revision
6fbdced1be1cb1154052f19f5ca64052e32dc819, Apache-2.0.
The upstream analytic Bessel estimates are retained; the barrier schedule
and potential invariant are sharpened. Original source, license and provenance
are preserved in third-party/formal-papers/.
-/
public import AiMath.QuantumRestrictedSharpScore

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

theorem restricted_sharp_barrier_score_le
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {d t : ℕ} {v : Fin d → H} {B δ bt b' : ℝ}
    (hd : 1 ≤ d) (hB : 0 < B) (hδ : δ=B/(d:ℝ))
    (hb_diff : b'=bt-δ) (hbt : 0 < bt) (hb' : 0 < b')
    (hcurve : bt+δ*(t:ℝ)=1/2)
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x,v j⟫_𝕜‖^2 ≤ B*‖x‖^2)
    (w : Fin t → H)
    (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) w-(bt:𝕜) • 1).PosDef)
    (hPot : Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w) bt ≤ (t:ℝ)/bt) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r => hG.eigenvalues r-b'
    let ψ' := ∑ r : Fin t, (μ r)⁻¹
    let Δ := Matrix.spectralBarrierPotential hG bt-ψ'
    let L := ((t:ℝ)+1)/b'-ψ'
    let c : Fin d → Fin t → 𝕜 := fun j r => ⟪∑ p : Fin t, U p r • w p,v j⟫_𝕜
    0 < L ∧
      (∑ j : Fin d, (1+(∑ r : Fin t, ‖c j r‖^2/μ r^2)+L*∑ r : Fin t, ‖c j r‖^2/μ r)) ≤
        (d:ℝ)*(L*(1-b')) := by
  intro hG U μ ψ' Δ L c
  have hd_pos : (0:ℝ) < d := by positivity
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hν : ∀ r : Fin t, 0 < hG.eigenvalues r-bt := fun r =>
    sub_pos.mpr ((Matrix.posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r)
  have hμ : ∀ r : Fin t, 0 < μ r := fun r => by
    have heq : μ r=(hG.eigenvalues r-bt)+δ := by simp [μ,hb_diff]; ring
    linarith [hν r]
  have hψ'_nn : 0 ≤ ψ' := Finset.sum_nonneg fun r _ => inv_nonneg.mpr (hμ r).le
  have hΔ_eq : Δ=∑ r : Fin t, δ/((hG.eigenvalues r-bt)*μ r) := by
    simp only [Δ,ψ',Matrix.spectralBarrierPotential_def,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hνr := (hν r).ne'
    have hμr := (hμ r).ne'
    have hdiff : μ r-(hG.eigenvalues r-bt)=δ := by simp [μ,hb_diff]
    field_simp
    linarith
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact Finset.sum_nonneg fun r _ =>
      div_nonneg hδ_pos.le (mul_nonneg (hν r).le (hμ r).le)
  have hμ2_le : (∑ r : Fin t, (μ r^2)⁻¹) ≤ Δ/δ := by
    rw [le_div_iff₀ hδ_pos,hΔ_eq,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    have hνle : hG.eigenvalues r-bt ≤ μ r := by simp [μ,hb_diff]; linarith
    have hprod_le : (hG.eigenvalues r-bt)*μ r ≤ μ r^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hνle (hμ r).le
    rw [inv_mul_eq_div,div_le_div_iff₀ (pow_pos (hμ r) 2) (mul_pos (hν r) (hμ r))]
    exact mul_le_mul_of_nonneg_left hprod_le hδ_pos.le
  have hx_norm_sq : ∀ r : Fin t, ‖∑ p : Fin t, U p r • w p‖^2=μ r+b' := fun r => by
    have hdot : star (U.transpose r) ⬝ᵥ (Matrix.gramMatrix (𝕜 := 𝕜) w *ᵥ U.transpose r) =
        ((hG.eigenvalues r:ℝ):𝕜) := by
      rw [hG.eigenvectorUnitary_transpose_apply r,hG.mulVec_eigenvectorBasis r,
        RCLike.real_smul_eq_coe_smul (K := 𝕜),dotProduct_smul,smul_eq_mul]
      have hunit_r : star ⇑(hG.eigenvectorBasis r) ⬝ᵥ ⇑(hG.eigenvectorBasis r)=(1:𝕜) := by
        rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K,hG.eigenvectorBasis.norm_eq_one r]
        norm_num
      rw [hunit_r,mul_one]
    have hgram : ((‖∑ p : Fin t, U p r • w p‖^2:ℝ):𝕜)=((hG.eigenvalues r:ℝ):𝕜) := by
      simpa [Matrix.transpose_apply] using
        (Matrix.star_dotProduct_gramMatrix_mulVec (𝕜 := 𝕜) w (U.transpose r)).symm.trans hdot
    have hre := congrArg RCLike.re hgram
    simp only [RCLike.ofReal_re] at hre
    linarith [show μ r+b'=hG.eigenvalues r by simp [μ]]
  have hc_sum : ∀ r : Fin t, (∑ j : Fin d, ‖c j r‖^2) ≤ B*(μ r+b') := fun r => by
    simpa [c,hx_norm_sq r] using hbessel (∑ p : Fin t, U p r • w p)
  have hsum_one : (∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r) ≤
      B*(t:ℝ)+B*b'*ψ' := by
    calc
      _ ≤ ∑ r : Fin t, (B*(μ r+b'))/μ r :=
        Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right (hc_sum r) (hμ r).le
      _ = ∑ r : Fin t, (B+B*b'*(μ r)⁻¹) := by
        apply Finset.sum_congr rfl
        intro r _
        field_simp [(hμ r).ne']
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_comm (t:ℝ) B,← Finset.mul_sum,ψ']
  have hsum_two : (∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r^2) ≤
      B*ψ'+(B*b'/δ)*Δ := by
    calc
      _ ≤ ∑ r : Fin t, (B*(μ r+b'))/μ r^2 :=
        Finset.sum_le_sum fun r _ => div_le_div_of_nonneg_right (hc_sum r) (pow_nonneg (hμ r).le 2)
      _ = ∑ r : Fin t, (B*(μ r)⁻¹+B*b'*(μ r^2)⁻¹) := by
        apply Finset.sum_congr rfl
        intro r _
        have hμr := (hμ r).ne'
        field_simp
      _ = B*ψ'+B*b'*(∑ r : Fin t, (μ r^2)⁻¹) := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,ψ']
      _ ≤ B*ψ'+B*b'*(Δ/δ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hμ2_le (mul_nonneg hB.le hb'.le)) _
      _ = _ := by ring
  have hscore_sum :
      (∑ j : Fin d, (1+(∑ r : Fin t, ‖c j r‖^2/μ r^2)+L*∑ r : Fin t, ‖c j r‖^2/μ r)) =
      (d:ℝ)+(∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r^2)+
        L*∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_div]
    · rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_div]
  have hpot' : ψ'+Δ ≤ (t:ℝ)/bt := by dsimp [Δ,ψ']; linarith
  have hs := restricted_sharp_score_scalar (t:ℝ) bt b' δ ψ' Δ hbt hb' hδ_pos hb_diff hcurve hΔ_nn hpot'
  have hL : 0 < L := hs.1
  have hBδ : B=(d:ℝ)*δ := by rw [hδ]; field_simp <;> ring
  refine ⟨hL,?_⟩
  calc
    _ = (d:ℝ)+(∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r^2)+
        L*∑ r : Fin t, (∑ j : Fin d, ‖c j r‖^2)/μ r := hscore_sum
    _ ≤ (d:ℝ)+(B*ψ'+(B*b'/δ)*Δ)+L*(B*(t:ℝ)+B*b'*ψ') :=
      add_le_add (add_le_add le_rfl hsum_two) (mul_le_mul_of_nonneg_left hsum_one hL.le)
    _ = (d:ℝ)*(1+δ*ψ'+b'*Δ+L*(δ*(t:ℝ)+δ*b'*ψ')) := by
      rw [hBδ]
      field_simp [hδ_pos.ne'] <;> ring
    _ ≤ (d:ℝ)*(L*(1-b')) := mul_le_mul_of_nonneg_left hs.2 hd_pos.le

#print axioms restricted_sharp_barrier_score_le

end AiMath.Quantum
