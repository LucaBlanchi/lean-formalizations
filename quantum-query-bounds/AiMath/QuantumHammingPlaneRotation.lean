module

public import AiMath.QuantumHammingPreparationProgram

@[expose] public section

namespace AiMath.Quantum.Hamming

/-- Algebra of the two-reflection plane. No state-preparation gate is
constructed from these vectors: they are arbitrary analysis vectors. -/
theorem amplification_plane_rotation {κ:Type*} [Fintype κ]
    (G:EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ)
    (v g h:EuclideanSpace ℂ κ) (θ:ℝ)
    (hc:Real.cos θ≠0)
    (hv:v=(Real.sin θ:ℂ) •g+(Real.cos θ:ℂ) •h)
    (hGg:G g=g-(2*(Real.sin θ:ℂ)) •v)
    (hGv:G v=(1-4*(Real.sin θ:ℂ)^2) •v+(2*(Real.sin θ:ℂ)) •g)
    (m:ℕ) :
    G^[m] v=(Real.sin ((2*(m:ℝ)+1)*θ):ℂ) •g+
      (Real.cos ((2*(m:ℝ)+1)*θ):ℂ) •h := by
  have hc':(Real.cos θ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hc
  have hs2:(Real.sin (2*θ):ℂ)=2*(Real.sin θ:ℂ)*(Real.cos θ:ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hc2:(Real.cos (2*θ):ℂ)=1-2*(Real.sin θ:ℂ)^2 := by
    exact_mod_cast Real.cos_two_mul_eq_one_sub θ
  have hg:G g=(Real.cos (2*θ):ℂ) •g-(Real.sin (2*θ):ℂ) •h := by
    rw [hGg,hv,hs2,hc2]
    module
  have hh:G h=(Real.sin (2*θ):ℂ) •g+(Real.cos (2*θ):ℂ) •h := by
    apply (smul_right_inj hc').mp
    have he: (Real.cos θ:ℂ) •G h=G v-(Real.sin θ:ℂ) •G g := by
      rw [hv,map_add,map_smul,map_smul]
      module
    rw [he,hGv,hGg,hv,hs2,hc2]
    have hsc:=Complex.sin_sq_add_cos_sq (θ:ℂ)
    match_scalars <;> ring_nf <;> linear_combination -(2*Complex.sin (θ:ℂ))*hsc
  have hstep (α:ℝ): G ((Real.sin α:ℂ) •g+(Real.cos α:ℂ) •h)=
      (Real.sin (α+2*θ):ℂ) •g+(Real.cos (α+2*θ):ℂ) •h := by
    rw [map_add,map_smul,map_smul,hg,hh,Real.sin_add,Real.cos_add]
    push_cast
    module
  have hall (k:ℕ) (α:ℝ):
      G^[k] ((Real.sin α:ℂ) •g+(Real.cos α:ℂ) •h)=
        (Real.sin (α+2*(k:ℝ)*θ):ℂ) •g+(Real.cos (α+2*(k:ℝ)*θ):ℂ) •h := by
    induction k generalizing α with
    | zero=>simp
    | succ k ih=>
      rw [Function.iterate_succ_apply,hstep,ih]
      congr 2 <;>push_cast <;>ring
  rw [hv,hall]
  congr 2 <;>ring

#print axioms amplification_plane_rotation
end AiMath.Quantum.Hamming
