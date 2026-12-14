module

/- Adapted from Formal Papers, Apache-2.0; see third-party/formal-papers. -/
public import AiMath.QuantumRestrictedSharpStep

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators ComplexOrder InnerProductSpace Matrix
private lemma sharp_notMem_range {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {d t : ℕ} {v : Fin d → H}
    (f : Fin t → Fin d) {j₀ : Fin d} {b' : ℝ} (hb' : 0 < b')
    (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) (Fin.snoc (v ∘ f) (v j₀)) - (b' : 𝕜) • 1).PosDef) :
    j₀ ∉ Set.range f := by
  rintro ⟨p, hp⟩
  let w' : Fin (t + 1) → H := Fin.snoc (v ∘ f) (v j₀)
  let z : Fin (t + 1) → 𝕜 := Fin.snoc (α := fun _ ↦ 𝕜) (Pi.single p (1 : 𝕜)) (-1)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have hlast := congrFun h0 (Fin.last t); simp [z] at hlast
  have hz_sum : ∑ i : Fin (t + 1), z i • w' i = 0 := by rw [Fin.sum_univ_castSucc]; simp [z, w', hp]
  have hlt := (Matrix.posDef_gramMatrix_sub_smul_iff w' b').mp hPD z hz_ne
  rw [hz_sum, norm_zero, zero_pow two_ne_zero] at hlt
  have hnn : 0 ≤ b' * ∑ i : Fin (t + 1), ‖z i‖ ^ 2 :=
    mul_nonneg hb'.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith

theorem restricted_sharp_induction {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {d : ℕ} (hd : 1 ≤ d) {v : Fin d → H}
    (hunit : ∀ j : Fin d, ‖v j‖ = 1) {B : ℝ} (hB : 0 < B)
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    let δ := B / (d : ℝ)
    let b : ℕ → ℝ := fun t ↦ 1 / 2 - (t : ℝ) * δ
    ∀ t : ℕ, t ≤ ⌊(d : ℝ) / (4 * B)⌋₊ →
      ∃ f : Fin t ↪ Fin d,
        (Matrix.gramMatrix (𝕜 := 𝕜) (v ∘ f) - (b t : 𝕜) • 1).PosDef ∧
          Matrix.spectralBarrierPotential
            (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) (v ∘ f)) (b t) ≤ (t : ℝ) / b t := by
  intro δ b t
  induction t with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, ?_, by simp [Matrix.spectralBarrierPotential_def]⟩
    have hsb : IsSelfAdjoint (b 0 : 𝕜) := by
      rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.isHermitian_gramMatrix _).sub (hsb.smul Matrix.isHermitian_one)) fun x hx ↦ ?_
    exact False.elim (hx (funext fun i ↦ i.elim0))
  | succ t ih =>
    intro htsucc
    have ht_le : t ≤ ⌊(d : ℝ) / (4 * B)⌋₊ := Nat.le_of_succ_le htsucc
    obtain ⟨f, hPD, hPot⟩ := ih ht_le
    have hδ_pos : 0 < δ := div_pos hB (Nat.cast_pos.mpr hd)
    have hb_diff : b (t + 1) = b t - δ := by simp only [b]; push_cast; ring
    have hbnds : ∀ s : ℕ, s ≤ ⌊(d : ℝ) / (4 * B)⌋₊ → 1 / 4 ≤ b s := by
      intro s hs
      have hdpos : (0 : ℝ) < d := by positivity
      have hfloor : (⌊(d : ℝ) / (4 * B)⌋₊ : ℝ) ≤ (d : ℝ) / (4 * B) :=
        Nat.floor_le (by positivity)
      have hscast : (s : ℝ) ≤ (⌊(d : ℝ) / (4 * B)⌋₊ : ℝ) := by exact_mod_cast hs
      have hsreal : (s : ℝ) ≤ (d : ℝ) / (4 * B) := hscast.trans hfloor
      have hprod := mul_le_mul_of_nonneg_right hsreal (div_pos hB hdpos).le
      have hcancel : (d : ℝ) / (4 * B) * (B / (d : ℝ)) = 1 / 4 := by
        field_simp [hB.ne',hdpos.ne'] <;> ring
      rw [hcancel] at hprod
      dsimp [b,δ]
      linarith
    have hb'_pos : 0 < b (t+1) := by linarith [hbnds (t+1) htsucc]
    have hbt : 0 < b t := by linarith [hbnds t ht_le]
    have hcurve : b t + δ * (t : ℝ) = 1/2 := by dsimp [b]; ring
    obtain ⟨j₀, hs_pos, hpot_le⟩ :=
      restricted_sharp_step hd hB rfl hb_diff hbt hb'_pos hcurve hbessel (v ∘ f) hPD hPot
    obtain ⟨hPD', hPot_eq⟩ :=
      Matrix.posDef_gramMatrix_snoc_and_potential_eq (v ∘ f) (hunit j₀) (by linarith) hPD hs_pos
    have hnotMem : j₀ ∉ Set.range f := sharp_notMem_range f hb'_pos hPD'
    have hinj : Function.Injective (Fin.snoc f j₀) := by
      intro p q hpq
      cases p using Fin.lastCases <;> cases q using Fin.lastCases
      · rfl
      · exact False.elim (hnotMem ⟨_, by simpa using hpq.symm⟩)
      · exact False.elim (hnotMem ⟨_, by simpa using hpq⟩)
      · congr 1; exact f.injective (by simpa using hpq)
    have hcomp : v ∘ (⟨Fin.snoc f j₀, hinj⟩ : Fin (t + 1) ↪ Fin d) = Fin.snoc (v ∘ f) (v j₀) := by
      ext i; cases i using Fin.lastCases <;> simp
    exact ⟨⟨Fin.snoc f j₀, hinj⟩, hcomp ▸ hPD', hcomp ▸ hPot_eq.symm ▸ (by simpa only [Nat.cast_add, Nat.cast_one] using hpot_le)⟩


#print axioms restricted_sharp_induction
end AiMath.Quantum
