module

public import Proofs.SamplingEmpirical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

def deviationEvent (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (a ε : ℝ) :=
  {b | ε ≤ |empirical F f b - a|}

variable [Nonempty ι] {a q η : ℝ}

omit [DecidableEq κ] in
theorem finite_concentration (hv : Valid (Fintype.card ι) p m)
    (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (hh : ∀ x, 0 ≤ x → |g x-f x| ≤ η*(1+x))
    (hK : 0 < K) (hg : LipschitzBits K (sampleTest F g))
    (hq : 0 < q) (hp : 2*q ≤ p) (hε : 0 < ε) (hη : 0 < η) (hη' : 6*η ≤ ε*q)
    (ht : |obs p none F f - ((1-p)*f 0+p*a)| ≤ η) :
    chance p m (deviationEvent F f a ε) ≤
      (Fintype.card ι+1:ℝ)*(2*exp (-cost 1 q*Fintype.card ι)) +
      (Fintype.card ι+1:ℝ)*(2*exp (-cost (K+|f 0-a|) η*Fintype.card ι)) := by
  let A := {b : Bits ι | pop b < Fintype.card ι*q}
  let B := {b : Bits ι | b ∈ deviationEvent F f a ε ∧ Fintype.card ι*q ≤ pop b}
  have hn : (0:ℝ)<Fintype.card ι := by positivity
  have hc : deviationEvent F f a ε ⊆ A ∪ B := by
    intro b hb
    exact (lt_or_ge (pop b) (Fintype.card ι*q)).imp id (fun h => ⟨hb,h⟩)
  apply (chance_mono hv hc).trans
  apply (chance_union hv A B).trans
  apply add_le_add
  · have hl : LipschitzBits 1 (@pop ι _) := fun b i => by rw [jump_pop,abs_one]
    apply probability hv zero_lt_one hq hl
    intro b hb
    rw [E_pop]
    change pop b < Fintype.card ι*q at hb
    exact le_trans (by nlinarith) (neg_le_abs _)
  apply probability hv (add_pos_of_pos_of_nonneg hK (abs_nonneg _)) hη
    (center_bound (a:=a) (u:=f 0) F hg)
  rintro b ⟨hb,hb'⟩
  have hd := deviation F b ((mul_pos hn hq).trans_le hb') hb
  have he' : |center F f (f 0) a b - center F g (f 0) a b| ≤ Fintype.card ι*(2*η) := by
    rw [center,center,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,abs_sub_comm]
    exact sample_error F he b hη hh
  have ha := center_error ⟨hv.hp.le,hv.hq.le⟩ F he hη hh
  have hi : |E p (sampleTest F f) - Fintype.card ι*((1-p)*f 0+p*a)| ≤ η * Fintype.card ι := by
    have hu := mul_le_mul_of_nonneg_right ht hn.le
    rw [←abs_of_pos hn,←abs_mul,sub_mul,obs,meanN,div_mul_cancel₀ _ hn.ne',mul_comm _ (Fintype.card ι:ℝ)] at hu
    rwa [abs_of_pos hn] at hu
  rw [center_mean]
  have hl := (mul_le_mul_of_nonneg_left hη' hn.le)
  have hz := mul_le_mul_of_nonneg_left hb' hε.le
  rw [le_abs] at hd ⊢
  rcases hd with hd|hd
  · left;linarith only [hd,hl,hz,abs_le.mp he',abs_le.mp ha,abs_le.mp hi]
  right;linarith only [hd,hl,hz,abs_le.mp he',abs_le.mp ha,abs_le.mp hi]

end Sampling

end ManovaMoments
