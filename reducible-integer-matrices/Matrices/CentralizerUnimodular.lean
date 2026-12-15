module

public import Matrices.AdelicAdditiveDet
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Matrices.AdelicAdditiveFiniteStab
public import Matrices.AdelicCanonicalHaar

@[expose] public section

namespace Matrices
open Matrix Equiv
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def centralizerDiagHom : (Fin n → Rˣ) →* GL (Fin n) R where
  toFun := additiveDiag
  map_one' := by apply Units.ext; simp [additiveDiag]
  map_mul' := by intros; apply Units.ext; simp [additiveDiag,diagonal_mul_diagonal]

theorem centralizer_diag_cycle (F : GL (Fin n) R →* ℝ)
    (hF : ∀ g, 0 < F g) (u : Fin n → Rˣ) (σ : Perm (Fin n)) :
    F (additiveDiag (u ∘ σ)) = F (additiveDiag u) := by
  let P : GL (Fin n) R := ⟨σ.permMatrix R,(σ⁻¹).permMatrix R,
    by rw [←permMatrix_mul,inv_mul_cancel,permMatrix_one],
    by rw [←permMatrix_mul,mul_inv_cancel,permMatrix_one]⟩
  have he : additiveDiag (u ∘ σ) * P = P * additiveDiag u := by
    apply Units.ext
    ext i j
    simp only [P,additiveDiag,Units.val_mul,diagonal_mul,mul_diagonal,Function.comp_apply,
      Perm.permMatrix,PEquiv.toMatrix_apply]
    by_cases h : j = σ i <;> simp [h,eq_comm]
  apply mul_right_cancel₀ (hF P).ne'
  rw [←map_mul,he,map_mul,mul_comm]

theorem centralizer_diag_eq_one (F : GL (Fin n) R →* ℝ)
    (hF : ∀ g, 0 < F g) (hz : ∀ g, (∀ h, g*h = h*g) → F g = 1) (u : Fin n → Rˣ) :
    F (additiveDiag u) = 1 := by
  let v : Fin n → Rˣ := ∏ σ : Perm (Fin n), u ∘ σ
  have hv (i j : Fin n) : v i = v j := by
    simp only [v,Finset.prod_apply,Function.comp_apply]
    exact Fintype.prod_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (by intro σ;simp)
  have he : F (additiveDiag v) = 1 := by
    apply hz
    intro g
    apply Units.ext
    ext i j
    simp only [additiveDiag,Units.val_mul,diagonal_mul,mul_diagonal]
    rw [hv i j,mul_comm]
  change (F.comp centralizerDiagHom) v = 1 at he
  rw [show v = ∏ σ : Perm (Fin n), u ∘ σ from rfl,map_prod] at he
  change ∏ σ : Perm (Fin n),F (additiveDiag (u ∘ σ)) = 1 at he
  simp_rw [centralizer_diag_cycle F hF u,Finset.prod_const,Finset.card_univ] at he
  exact (pow_left_inj₀ (hF _).le zero_le_one Fintype.card_pos.ne').mp (he.trans (one_pow _).symm)

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G]

theorem centralizer_modular_of_set (μ : Measure G) [μ.IsHaarMeasure] {g : G}
    (S : Set G) (hc : IsCompact S) (hi : (interior S).Nonempty)
    (he : (fun x => x*g) ⁻¹' S = S) : Measure.modularCharacter g = 1 := by
  have hh := congrArg (fun m : Measure G => m S)
    (Measure.map_right_mul_eq_modularCharacterFun_smul μ g)
  change Measure.map (fun x => x*g) μ S = (Measure.modularCharacter g • μ) S at hh
  rw [Measure.map_apply (measurable_mul_const _) hc.measurableSet,he,
    Measure.smul_apply,ENNReal.smul_def] at hh
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj
    (Measure.measure_pos_of_nonempty_interior μ hi).ne' hc.measure_ne_top).mp
      (hh.symm.trans (by simp)))

theorem centralizer_modular_center (μ : Measure G) [μ.IsHaarMeasure] (g : G)
    (hc : ∀ h, g*h = h*g) : Measure.modularCharacter g = 1 := by
  obtain ⟨B,hcB,hB⟩ := exists_compact_mem_nhds (1:G)
  have he := Measure.map_right_mul_eq_modularCharacterFun_smul μ g
  rw [show (· * g) = (g * ·) from funext fun h => (hc h).symm,map_mul_left_eq_self] at he
  have hh := congrArg (fun m : Measure G => m B) he
  change μ B = (Measure.modularCharacter g • μ) B at hh
  rw [Measure.smul_apply,ENNReal.smul_def] at hh
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj
    (Measure.measure_pos_of_nonempty_interior μ ⟨1,mem_interior_iff_mem_nhds.mpr hB⟩).ne'
      hcB.measure_ne_top).mp (hh.symm.trans (by simp)))

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_tail_product (g : AdelicGL K n)
    (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    (adelicGLProduct K n g).1 = 1 ∧ (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n := by
  have hg := additiveTail_entry g h
  have hi := additiveTail_entry g⁻¹ (fun i => by rw [map_inv];exact (additiveTail n i).inv_mem (h i))
  refine ⟨Units.ext hg.1,?_,?_⟩
  · exact (finiteIntegral_entries _).mpr hg.2
  · exact (finiteIntegral_entries _).mpr hi.2

attribute [local instance] adelicGL_locallyCompact

theorem centralizer_modular_tail (g : AdelicGL K n)
    (h : ∀ i, additiveGLAt n i g ∈ additiveTail n i) :
    Measure.modularCharacter g = 1 := by
  obtain ⟨ha,hf⟩ := centralizer_tail_product g h
  let e := adelicGLProduct K n
  let C := (IntegralFiniteGL K n : Set (FiniteAdelicGL K n))
  have hl : LocallyCompactSpace (ArchAdelicGL K n) := by
    exact (archGLSplit K n).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  obtain ⟨B,hc,hB⟩ := exists_compact_mem_nhds (1 : ArchAdelicGL K n)
  have hc' : IsCompact (e ⁻¹' (B ×ˢ C)) := e.toHomeomorph.isCompact_preimage.mpr
    (hc.prod (integralFiniteGL_compact_open K n).1)
  have hi : (interior (e ⁻¹' (B ×ˢ C))).Nonempty := by
    refine ⟨1,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply e.continuous.continuousAt.preimage_mem_nhds
    change B ×ˢ C ∈ nhds (e 1)
    rw [map_one]
    exact prod_mem_nhds hB ((integralFiniteGL_compact_open K n).2.mem_nhds
      (IntegralFiniteGL K n).one_mem)
  refine centralizer_modular_of_set (canonicalAdelicHaar K n) _ hc' hi ?_
  ext x
  simp only [Set.mem_preimage,Set.mem_prod,map_mul,Prod.fst_mul,Prod.snd_mul,e,ha,mul_one]
  exact and_congr_right fun _ => (IntegralFiniteGL K n).mul_mem_cancel_right hf

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

attribute [local instance] adelicGL_locallyCompact
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem adelicGL_modular_eq_one (g : AdelicGL K n) : Measure.modularCharacter g = 1 := by
  let F : AdelicGL K n →* ℝ := {
    toFun := fun x => Measure.modularCharacter x
    map_one' := by simp
    map_mul' := by intros;simp }
  have hp (x : AdelicGL K n) : 0 < F x := NNReal.coe_pos.mpr (Measure.modularCharacterFun_pos x)
  let S : Subgroup (AdelicGL K n) := {
    carrier := {x | F x = 1}
    one_mem' := map_one _
    mul_mem' := by
      intro a b ha hb
      exact (map_mul F a b).trans (congrArg₂ (· * ·) ha hb |>.trans (mul_one _))
    inv_mem' := by
      intro a ha
      change F a⁻¹ = 1
      change F a = 1 at ha
      apply mul_left_cancel₀ (hp a).ne'
      rw [← map_mul,mul_inv_cancel,map_one,ha,one_mul] }
  have hd : ∀ u, additiveDiag u ∈ S := centralizer_diag_eq_one F hp (by
    intro x hx
    change (Measure.modularCharacter x:ℝ) = 1
    rw [centralizer_modular_center (canonicalAdelicHaar K n) x hx,NNReal.coe_one])
  have ht : ∀ i j hij c, additiveShear i j hij c ∈ S := additiveShear_character F hp
  have hu : ∀ x : AdelicGL K n, (∀ i, additiveGLAt n i x ∈ additiveTail n i) → x ∈ S := by
    intro x hx
    change (Measure.modularCharacter x:ℝ) = 1
    rw [centralizer_modular_tail x hx,NNReal.coe_one]
  exact NNReal.coe_injective (show F g = 1 from additive_patch (additiveGLAt n)
    (additiveTail n) S hu (additiveGLAt_lift S hd ht) g (additiveTail_bad g))

theorem adelicGL_right (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g,
    show Measure.modularCharacterFun g = 1 from adelicGL_modular_eq_one g,one_smul]

instance canonicalAdelicHaar_right (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (canonicalAdelicHaar K n).IsMulRightInvariant := adelicGL_right _


open MeasureTheory.Measure in
/-- The involution argument for inner regular Haar measure also works in a
noncommutative group once right invariance has been established. -/
theorem adelicGL_inv (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have := adelicGL_right μ
  constructor
  let c : ℝ≥0∞ := haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := isMulLeftInvariant_eq_smul_of_innerRegular μ.inv μ
  have he : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← inv_def μ,hc,Measure.map_smul _ measurable_inv.aemeasurable,← inv_def μ,hc,smul_smul,pow_two]
  rw [Measure.map_map measurable_inv measurable_inv,inv_involutive.comp_self,Measure.map_id] at he
  let A : PositiveCompacts (AdelicGL K n) := Classical.arbitrary _
  have hx : c^2 * μ A = 1^2 * μ A := by
    conv_rhs => rw [he]
    simp
  have hu := (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior _ A.interior_nonempty).ne'
    A.isCompact.measure_ne_top).mp hx
  rw [hc,(ENNReal.pow_right_strictMono two_ne_zero).injective hu,one_smul]

instance canonicalAdelicHaar_inv (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (canonicalAdelicHaar K n).IsInvInvariant := adelicGL_inv _

end
end Matrices
