module

public import AiMath.QuantumHammingPreparationBasis

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

 theorem real_coeff_packet_norm {E J:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype J] (basis:J → E) (hb:Orthonormal ℂ basis) (coeff:J → ℝ)
    (hmass:(∑j,(coeff j)^2)=1) : ‖∑j,(coeff j:ℂ) •basis j‖=1 := by
  have hreal (r:ℝ):RCLike.re (r:ℂ)=r:=rfl
  have he:‖∑j,(coeff j:ℂ) •basis j‖^2=1 :=by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E,hb.inner_sum]
    simpa only [map_sum,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_pow,hreal,←pow_two] using hmass
  nlinarith [norm_nonneg (∑j,(coeff j:ℂ) •basis j)]

 theorem initialPreparationPacket_norm (n L:ℕ) (hn:0<n) (coeff:Fin (n+1) → ℝ)
    (hmass:(∑t,(coeff t)^2)=1) : ‖initialPreparationPacket n L hn coeff‖=1 := by
  exact real_coeff_packet_norm _
    (historyRadialBasis_orthonormal n L hn 0 (fun _=>false) (Nat.zero_le _)) coeff hmass

#print axioms initialPreparationPacket_norm
end AiMath.Quantum.Hamming
