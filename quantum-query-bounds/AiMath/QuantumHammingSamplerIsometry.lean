module

/-
Copyright (c) 2026. Released under Apache 2.0.
The ordered-pair isometry and norm calculation follow the constructive
AIS pair-finder in google-deepmind/formal-papers, revision
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Computability/QueryComplexity/SymmetricExactQuery.lean.
The map is exported here for the finite Hamming-weight matching walk.
-/
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumQuery
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

abbrev HammingSamplerPort (r : ℕ) := Option (Fin r×Fin r)

/-- The exact finite pair-difference identity underlying the sampler. -/
theorem hamming_ordered_pair_norm (r : ℕ) (v : Fin r→ℂ) :
    (∑i,∑j,‖v i-v j‖^2)=2*(r:ℝ)*(∑j,‖v j‖^2)-2*‖∑j,v j‖^2 := by
  have hdiff (a b : ℂ) : ‖a-b‖^2=‖a‖^2+‖b‖^2-(a*star b+star a*b).re := by
    have he : ((a-b)*star (a-b)).re=(a*star a+b*star b-(a*star b+star a*b)).re := by
      congr 1; rw [star_sub]; ring
    have hm (z : ℂ) : (z*star z).re=‖z‖^2 := by
      rw [Complex.star_def,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re]
    rw [←hm (a-b),he,Complex.sub_re,Complex.add_re,hm a,hm b]
  simp_rw [hdiff,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  have hcross : (∑i,∑j,(v i*star (v j)+star (v i)*v j).re)=2*‖∑j,v j‖^2 := by
    simp_rw [←Complex.re_sum]
    let S : ℂ := ∑j,v j
    have halg : (∑ i : Fin r,∑ j : Fin r,(v i*star (v j)+star (v i)*v j))=S*star S+star S*S := by
      simp only [S,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,star_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [halg,Complex.add_re,mul_comm (star S) S,Complex.star_def,Complex.mul_conj',
      ←Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [hcross]
  ring

/-- Failure plus ordered-pair ports. Opposite orientations have opposite
amplitudes; their factor sqrt(2) makes this equivalent to unordered edges. -/
noncomputable def hammingSamplerIsometry (r : ℕ) [NeZero r] :
    EuclideanSpace ℂ (Fin r)→ₗᵢ[ℂ]EuclideanSpace ℂ (HammingSamplerPort r) := by
  let c : ℂ := (((Real.sqrt r)⁻¹:ℝ):ℂ)
  let c2 : ℂ := (((Real.sqrt (2*r))⁻¹:ℝ):ℂ)
  have hr : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  refine
    { toFun := fun v => WithLp.toLp 2 fun p =>
        match p with
        | none => c * (∑ j : Fin r, v.ofLp j)
        | some (i, j) => c2 * (v.ofLp i - v.ofLp j)
      map_add' := ?_
      map_smul' := ?_
      norm_map' := ?_ }
  · intro v w
    ext p
    cases p with
    | none =>
      change c*(∑ j : Fin r,(v.ofLp j+w.ofLp j))=c*(∑ j : Fin r,v.ofLp j)+c*(∑ j : Fin r,w.ofLp j)
      rw [Finset.sum_add_distrib]
      ring
    | some p => obtain ⟨i,j⟩:=p; simp only [PiLp.add_apply]; ring
  · intro a v
    ext p
    cases p with
    | none => simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,←Finset.mul_sum]; ring
    | some p => obtain ⟨i,j⟩:=p; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
  · intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_option,Fintype.sum_prod_type]
    change ‖c*∑j,v.ofLp j‖^2+(∑i,∑j,‖c2*(v.ofLp i-v.ofLp j)‖^2)=∑j,‖v.ofLp j‖^2
    have hc : ‖c‖^2=(r:ℝ)⁻¹ := by
      simp [c,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hr.le]
    have hc2 : ‖c2‖^2=(2*(r:ℝ))⁻¹ := by
      change ‖(((Real.sqrt (2*(r:ℝ)))⁻¹:ℝ):ℂ)‖^2=(2*(r:ℝ))⁻¹
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    simp_rw [norm_mul,mul_pow,hc,hc2,←Finset.mul_sum]
    rw [hamming_ordered_pair_norm]
    field_simp [hr.ne']
    ring

 theorem hammingSamplerIsometry_fail (r : ℕ) [NeZero r]
    (v : EuclideanSpace ℂ (Fin r)) :
    (hammingSamplerIsometry r v).ofLp none=(((Real.sqrt r)⁻¹:ℝ):ℂ)*∑j,v.ofLp j := rfl

 theorem hammingSamplerIsometry_pair (r : ℕ) [NeZero r]
    (v : EuclideanSpace ℂ (Fin r)) (i j : Fin r) :
    (hammingSamplerIsometry r v).ofLp (some (i,j))=
      (((Real.sqrt (2*r))⁻¹:ℝ):ℂ)*(v.ofLp i-v.ofLp j) := rfl

#print axioms hammingSamplerIsometry
end AiMath.Quantum
