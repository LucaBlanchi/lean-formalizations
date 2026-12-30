module

public import Proofs.NoisePrimitive
public import Proofs.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

variable {M N K : ℝ}

theorem split_b (hN : 0 < N) (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hM : M=γ*N) (hK : K=N*p) (hb : Benchmark γ p 1 e) :
    0 < e ∧ b M N (K*e) = log (1-e) - log e := by
  have he : 0 < e := hb.1.lt_of_ne (by
    intro ht
    have := hb.2.2.2
    rw [←ht] at this
    norm_num at this)
  have he' := sub_pos.mpr hb.2.1
  have hv := sub_pos.mpr ((div_lt_one hg).mpr hb.2.2.1)
  have hw : 0 < 1-p*e := by nlinarith
  have hh := hb.2.2.2
  rw [one_mul] at hh
  refine ⟨he,?_⟩
  rw [b,←log_div he'.ne' he.ne']
  congr 1
  rw [div_eq_div_iff (by rw [hM,hK];exact mul_ne_zero hN.ne' (by
    have hu := mul_lt_mul_of_pos_right hb.2.2.1 hN; linarith)) he.ne',hM,hK]
  field_simp at hh
  linear_combination N^2*hh

theorem entropy (hN : 0 < N) (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hM : M=γ*N) (hK : K=N*p) (hb : Benchmark γ p 1 e) :
    -boundary M N (K*e) - (K*e*log e + (K-K*e)*log (1-e)) = K*logLaw γ p e := by
  obtain ⟨he,hs⟩ := split_b hN hg hp hq hM hK hb
  have hh := hb.2.2.2
  rw [one_mul] at hh
  have he' := sub_pos.mpr hb.2.1
  have hv := sub_pos.mpr ((div_lt_one hg).mpr hb.2.2.1)
  have hw : 0 < 1-p*e := by nlinarith
  have ha := congrArg log hh
  rw [log_mul he.ne' hw.ne',log_mul hv.ne' he'.ne'] at ha
  have h1 : (M-K*e)/M=1-p*e/γ := by rw [hM,hK];field_simp
  have h2 : (N-K*e)/N=1-p*e := by rw [hK];field_simp
  rw [boundary,piece,piece,h1,h2,logLaw,hK,hM,show log e=log (1-p*e/γ)+log (1-e)-log (1-p*e) by linarith]
  field_simp
  ring


end Noise

end ManovaMoments
