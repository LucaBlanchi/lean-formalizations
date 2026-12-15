module

public import Matrices.PrescribedCentral

@[expose] public section
namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

local instance sfGaussSum (ι κ : Type) [Fintype ι] [Fintype κ] : SFinite (matrixVolume ι κ) := by
  change SFinite (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure ℝ))))
  infer_instance

local instance sfReal (ι : Type) [Fintype ι] [DecidableEq ι] : SFinite (realHaar ι) := by
  unfold realHaar
  infer_instance

variable {ι κ H K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace H] [MeasurableSpace K]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem gauss_equivariant (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (Z : Matrix κ ι ℝ) (U : Matrix ι κ ℝ)
    (e : Equiv.Perm (ι ⊕ κ)) (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) :
    (gauss P Z (U*Q) Q).submatrix e id * fromBlocks M 0 0 N =
      (gauss (P*M) Z (U*(Q*N)) (Q*N)).submatrix e id := by
  rw [show (gauss P Z (U*Q) Q).submatrix e id * fromBlocks M 0 0 N =
    (gauss P Z (U*Q) Q * fromBlocks M 0 0 N).submatrix e id from
      (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm]
  simp [gauss,fromBlocks_multiply,Matrix.add_mul,Matrix.mul_assoc]

theorem Central.bound_sum {L : Central A H} {R : Central B K}
    {μ : Measure H} {ν : Measure K} [SFinite μ] [SFinite ν]
    {T : ℝ} (ht : 0 < T) (hd : LinearMap.det (Matrices.sylvester A B) ≠ 0)
    {C D : ℝ≥0∞}
    (hl : L.bound μ ((Fintype.card (ι ⊕ κ) : ℝ)^2 * T) C)
    (hr : R.bound ν ((Fintype.card (ι ⊕ κ) : ℝ)^2 * T) D)
    [Nonempty (ι ⊕ κ)] :
    (L.sum R).bound (μ.prod ν) T
      (((Fintype.card (ι ⊕ κ)).factorial : ℝ≥0∞) *
        ((C * (D * sepCost A B ((Fintype.card (ι ⊕ κ) : ℝ)^2*T))) *
          (2:ℝ≥0∞)^(Fintype.card κ * Fintype.card ι))) := by
  intro F hf hz c hc
  let S := (Fintype.card (ι ⊕ κ) : ℝ)^2*T
  have hs : 0 < S := by unfold S;positivity
  refine le_trans (realHaar_blocks hf (fun G h => (hz G h).1)
    (C := C * (D * (c * sepCost A B S))) ?_) ?_
  rotate_left
  · unfold S
    apply le_of_eq
    ac_rfl
  intro e Z hZ
  let f (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) :=
    F ((gauss P Z (U*Q) Q).submatrix e id)
  have hm : Measurable (fun z : (Matrix ι ι ℝ × Matrix κ κ ℝ) × Matrix ι κ ℝ =>
      f z.1.1 z.1.2 z.2) :=
    hf.comp ((realHaar_permute e).measurable.comp
      (gauss_measurable measurable_fst.fst measurable_const measurable_snd measurable_fst.snd))
  have hg (P Q U) (h : f P Q U ≠ 0) :=
    gauss_bound hZ e (hz _ h).1 (hz _ h).2
  refine fibre_product hl hr (fun P => measurable_rect_mul measurable_const L.meas)
    (fun Q => measurable_rect_mul measurable_const R.meas) (F := f) hm ?_ ?_ ?_
  · intro P Q U h
    obtain ⟨hp,hq,ha,hb,_⟩ := hg P Q U h
    exact ⟨⟨hp,ha⟩,hq,hb⟩
  · intro P Q hp hq
    refine ⟨{U | frob (U*orb B Q - orb A P*U) ≤ S}, ?_, (sepCost_eq hp hq hs hd).le,?_⟩
    · exact (Matrices.sylvester (orb A P) (orb B Q)).continuous_of_finiteDimensional.measurable
        (measurable_frob_ball ι κ S)
    intro h k U hu
    have hh := (hg _ _ U hu).2.2.2.2
    rw [L.orb_eq hp,R.orb_eq hq] at hh
    exact hh
  intro P Q U hp hq
  let G := (gauss P Z (U*Q) Q).submatrix e id
  have hn : G.det ≠ 0 := by
    apply abs_ne_zero.mp
    unfold G
    rw [show |((gauss P Z (U*Q) Q).submatrix e id).det| = |(gauss P Z (U*Q) Q).det| from
      abs_det_submatrix_equiv_equiv e (Equiv.refl _) _,det_gauss]
    exact abs_ne_zero.mpr (mul_ne_zero hp hq)
  have h := hc G hn
  have ht' : Measurable (fun x => F (G * (L.sum R).act x)) :=
    hf.comp (measurable_rect_mul measurable_const (L.sum R).meas)
  rw [lintegral_prod _ ht'.aemeasurable] at h
  simpa only [Central.sum, G, gauss_equivariant, f] using h

end
end Matrices.Prescribed
