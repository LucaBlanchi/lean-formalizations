module

public import Proofs.NoiseJensen
public import Proofs.NoiseEntropy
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

variable {M N : ℝ}

theorem log_w (he : 0<e) (hf : e<1) (hj : j ≤ k) :
    log (w e k j) = j * log e + (k-(j:ℝ)) * log (1-e) := by
  have := sub_pos.mpr hf
  rw [w,log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hj]

theorem score_bound (hN : 0 < N) (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hM : M=γ*N) (hK : (k:ℝ)=N*p) (hb : Benchmark γ p 1 e)
    (hm : M ≤ N) (hk : (k:ℝ) < M) (hj : j ≤ k) :
    k*logLaw γ p e - j*d - ((j:ℝ)-k*e)^2/(M-k*e) ≤
      -boundary M N j - j*d - log (w e k j) := by
  obtain ⟨he,hs⟩ := split_b hN hg hp hq hM hK hb
  have ht := entropy hN hg hp hq hM hK hb
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hk' : (k:ℝ)*e<M := by nlinarith [hb.2.1,Nat.cast_nonneg (α:=ℝ) k]
  have hu := boundary_bound (by rw [hM];positivity) hm (hj'.trans_lt hk) hk'
  rw [hs] at hu
  rw [←ht,log_w he hb.2.1 hj]
  linarith

omit [DecidableEq κ] in
theorem ave_weighted (F : Matrix κ ι ℂ) (e : ℝ) (hj : j ≤ Fintype.card ι) :
    ave (weighted F e k) j = ave (volume F) j - log (w e k j) := by
  unfold weighted
  rw [ave_sub]
  congr 1
  rw [←ave_const hj (log (w e k j))]
  exact ave_congr (fun _ hs => by rw [hs])

theorem average_bound (he : 0 < e) (hf : e < 1) (hk : (k:ℝ)<M) (L d : ℝ) :
    L-k*e*d-1 ≤ E e (fun b : Bits (Fin k) =>
      L-pop b*d - (pop b-k*e)^2/(M-k*e)) := by
  have hu : (k:ℝ)*e<M := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hv := sub_pos.mpr hu
  have hh : (k:ℝ)*e*(1-e) ≤ M-k*e := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (1-e))]
  have ht := (div_le_one hv).mpr ((variance k ⟨he.le,hf.le⟩).trans hh)
  have heq : E e (fun b : Bits (Fin k) => (pop b-k*e)^2/(M-k*e)) =
      E e (fun b : Bits (Fin k) => (pop b-k*e)^2) / (M-k*e) := by
    simp only [E,Finset.sum_div,mul_div_assoc]
  rw [E_sub,E_sub,E_const,heq]
  have hh' : E e (fun b : Bits (Fin k) => pop b*d) = k*e*d := by
    simp_rw [mul_comm (pop _) d]
    rw [E_mul,E_pop,Fintype.card_fin,mul_comm]
  rw [hh']
  exact sub_le_sub_left ht _


end Noise

end ManovaMoments
