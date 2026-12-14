module

public import AiMath.QuantumHammingSamplerUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum

noncomputable def hammingUniformSignal (r : ℕ) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (fun _=>(((Real.sqrt r)⁻¹:ℝ):ℂ))

/-- The failure port is an actual sampler image, uniformly in the input. -/
theorem hammingSampler_uniform (r : ℕ) [NeZero r] :
    hammingSamplerIsometry r (hammingUniformSignal r)=ket none := by
  have hr : 0<(r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  ext p
  cases p with
  | none =>
    rw [hammingSamplerIsometry_fail]
    simp only [hammingUniformSignal,WithLp.ofLp_toLp,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ket_apply,ite_true]
    have hs : (Real.sqrt (r:ℝ))^2=(r:ℝ) := Real.sq_sqrt hr.le
    have hn : Real.sqrt (r:ℝ)≠0 := (Real.sqrt_pos.mpr hr).ne'
    have hc : (((Real.sqrt (r:ℝ))⁻¹:ℝ):ℂ)*
        ((r:ℂ)*(((Real.sqrt (r:ℝ))⁻¹:ℝ):ℂ))=1 := by
      norm_cast
      field_simp
      nlinarith [hs]
    exact hc
  | some ij =>
    rw [hammingSamplerIsometry_pair]
    simp [hammingUniformSignal,ket_apply]

/-- Exact first-step amplitudes from the failure port. This is obtained
from the physical signal oracle, before any radial recurrence is invoked. -/
theorem hammingSamplerK_fail (r : ℕ) [NeZero r] (x : Cube r) :
    hammingSamplerK r x (ket none)=hammingSamplerIsometry r
      (WithLp.toLp 2 (fun i=>(bitSign (x i):ℂ)*(((Real.sqrt r)⁻¹:ℝ):ℂ))) := by
  rw [←hammingSampler_uniform r,hammingSamplerK_signal]
  rfl

#print axioms hammingSamplerK_fail
end AiMath.Quantum
