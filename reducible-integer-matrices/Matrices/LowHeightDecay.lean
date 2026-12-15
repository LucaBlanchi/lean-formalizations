module

public import Matrices.LowHeightEncoding
public import Matrices.SylvesterIntegral

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

private theorem lowHeight_pointwise {k l : ℕ} {T J L R D : ℝ}
    (G : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (henc : ∀ (A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
      (W : Submodule ℚ (Fin (k+l) → ℚ)), (∀ i j, |(A i j : ℝ)| ≤ T) →
      lowHeightIncidence k l J (A.map (Int.castRingHom ℚ)) W →
      ∃ γ : GL (Fin (k+l)) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈ twoBlockReductionDomain k l R D ∧
        Submodule.span ℚ (Set.range fun j : Fin k => fun i => (γ i (j.castAdd l) : ℚ)) = W ∧
        lowOrderValid k l (G * (integralGLMap _ γ).val) J L ((γ⁻¹).val * A * γ.val))
    {I : Type*} [Fintype I] (A : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
    (W : I → Submodule ℚ (Fin (k+l) → ℚ))
    (hi : Function.Injective (fun i => (A i,W i)))
    (ha : ∀ i j p, |(A i j p : ℝ)| ≤ T)
    (hw : ∀ i, lowHeightIncidence k l J ((A i).map (Int.castRingHom ℚ)) (W i)) :
    (Fintype.card I : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (k+l)) ℤ, (qrUpper ⁻¹' twoBlockReductionDomain k l R D).indicator
        (lowOrderCountFin k l J L) (G * (integralGLMap _ γ).val) := by
  classical
  choose γ hd hs hv using fun i => henc (A i) (W i) (ha i) (hw i)
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  let F := fun g => Finset.univ.filter fun j => γ j = g
  have he : (Fintype.card I : ℝ≥0∞) = ∑ g ∈ Finset.univ.image γ, ((F g).card:ℝ≥0∞) := by
    have hh := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ.image γ)
      (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
    simpa [F] using hh.symm
  rw [he]
  apply Finset.sum_le_sum
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' twoBlockReductionDomain k l R D from hd i)]
  let M := fun j : F (γ i) => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F (γ i)) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    have hγ := (hg j).trans (hg j').symm
    apply Subtype.ext
    apply hi
    apply Prod.ext
    · apply (integralConjugation ((γ j'.val)⁻¹)).injective
      simpa [integralConjugation,M,hγ] using heq
    · change W j.val = W j'.val
      rw [← hs,← hs,hγ]
  have hv' (j : F (γ i)) : lowOrderValid k l (G * (integralGLMap _ (γ i)).val) J L (M j) := by
    rw [← hg j]
    exact hv j.val
  rw [← Fintype.card_coe]
  exact lowOrderCountFin_card_le _ M hm hv'

/-- Lemma 5. We count incidences, not just matrices: the same integral matrix
can appear with different invariant subspaces in a single sample. -/
theorem lowHeight_incidence_decay (k l : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (A : I → Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℤ)
      (W : I → Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)),
      Function.Injective (fun i => (A i,W i)) →
      (∀ i j p, |(A i j p : ℝ)| ≤ T) →
      (∀ i, lowHeightIncidence (k+1) (l+1) (lowOrderCutoff k l T ε)
        ((A i).map (Int.castRingHom ℚ)) (W i)) →
      (Fintype.card I : ℝ) ≤ η * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T := by
  let n := (k+1)+(l+1)
  let c := 4 * (n : ℝ)^3
  have hc : 0 < c := by unfold c n; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := lowHeight_encoding k l
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let m := matrixVolume (Fin n) (Fin n) Ω
  have hm : 0 < m.toReal := ENNReal.toReal_pos hp.ne' hf
  filter_upwards [eventually_ge_atTop (2:ℝ),low_order_integral_decay k l hB hD hc hε
    (mul_pos hη hm)] with T hT hupper
  intro I _ A W hi ha hw
  let S := qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  have hs : MeasurableSet S := (twoBlockReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (Fintype.card I : ℝ≥0∞)) hs
    (measurable_lowOrderCountFin (k+1) (l+1) (lowOrderCutoff k l T ε) (c*T)) (fun G hG =>
      lowHeight_pointwise G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2)
        A W hi ha hw)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans hupper)
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  have he : ((k+1)+(l+1))^2-(k+1)*(l+1) = (k+1)^2+(l+1)^2+(k+1)*(l+1) := by
    rw [Nat.sub_eq_of_eq_add (by ring :
      ((k+1)+(l+1))^2 = (k+1)^2+(l+1)^2+(k+1)*(l+1)+(k+1)*(l+1))]
  rw [he]
  apply le_of_mul_le_mul_right _ hm
  exact hr.trans_eq (by ring)

end
end Matrices
namespace Matrices
open Real Filter Asymptotics
variable {k l : ℕ}

def lowHeightFamily (k l : ℕ) (b : Body) (ε T : ℝ) :
    Set (Mat ((k+1)+(l+1)) × Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)) :=
  {p | InRegion b T p.1 ∧ lowHeightIncidence (k+1) (l+1) (lowOrderCutoff k l T ε) p.1 p.2}

theorem lowHeight_decay (k l : ℕ) (b : Body) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, (lowHeightFamily k l b ε T).Finite ∧
      ((lowHeightFamily k l b ε T).ncard:ℝ) ≤
        η * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T := by
  filter_upwards [lowHeight_incidence_decay.{0} k l hε hη] with T h
  let S := lowHeightFamily k l b ε T
  have hh (s : Finset (Mat ((k+1)+(l+1)) × Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)))
      (hs : ↑s ⊆ S) :
      (s.card:ℝ) ≤ η * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T := by
    choose z hz hb using fun (i : s) => (hs i.property).1.1
    let A := fun i : s => Matrix.of (z i)
    have he (i : s) : (A i).map (Int.castRingHom ℚ) = i.val.1 :=
      Matrix.ext fun j p => (hz i j p).symm
    rw [← Fintype.card_coe]
    apply h A (fun i => i.val.2) _ hb
    · intro i
      rw [he]; exact (hs i.property).2
    · intro i j hij
      apply Subtype.ext
      apply Prod.ext
      · rw [← he i,← he j,show A i = A j from congrArg Prod.fst hij]
      · exact (Prod.mk.inj hij).2
  have hfin : S.Finite := finite_of_weighted_count (a := 1) zero_lt_one
    (b := η * T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T) (fun s hs => by
      rw [one_mul]; exact hh s hs)
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hh hfin.toFinset (by simp)

theorem lowHeight_isLittleO (k l : ℕ) (b : Body) {ε : ℝ} (hε : 0 < ε) :
    (fun T => ((lowHeightFamily k l b ε T).ncard:ℝ)) =o[atTop]
      (fun T : ℝ => T^(((k+1)+(l+1))^2-(k+1)*(l+1)) * log T) := by
  rw [Asymptotics.isLittleO_iff]
  intro η hη
  filter_upwards [eventually_ge_atTop (1:ℝ),lowHeight_decay k l b hε hη] with T ht h
  have := log_nonneg ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),← mul_assoc]
  exact h.2

end Matrices
