module

public import Proofs.HaarAngle
public import Proofs.HaarOptimize
public import Proofs.SamplingExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

open Real

def Rapid (γ p t : ℝ) :=
  ∃ η c : ℝ, 0<η ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A B : Submodule ℝ V), finrank ℝ V=n →
      (finrank ℝ A:ℝ) ≤ (p+η)*n → (finrank ℝ B:ℝ) ≤ (γ+η)*n →
      mass (overflow A B t) ≤ exp (-c*n)

theorem rapid_one (γ p : ℝ) (ht : 1 ≤ t) : Rapid γ p t := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,Eventually.of_forall ?_⟩
  intro n V _ _ _ A B _ _ _
  have hh : overflow A B t = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro T ⟨x,_,h⟩
    have hu := B.norm_starProjection_apply_le (act T x)
    rw [norm_act] at hu
    exact h.not_ge ((pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) ht))
  rw [hh,mass_empty]
  exact (exp_pos _).le

theorem floor_exp (hη : 0 < η) (he : η < 1) (hn : 2/η ≤ r) :
    (1-η)^⌊η*r⌋₊ ≤ exp (-(η^2/2)*r) := by
  have hh : 1-η ≤ exp (-η) := by linarith [add_one_le_exp (-η)]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr he.le) hh _)
  rw [←exp_nat_mul,exp_le_exp]
  have hw : η*r/2 ≤ (⌊η*r⌋₊:ℝ) := by linarith [(div_le_iff₀ hη).mp hn,Nat.lt_floor_add_one (η*r)]
  linarith only [mul_le_mul_of_nonneg_right hw hη.le]

theorem rapid_of_setup {G R : ℝ} (s : Setup G R L η) (ht : L^2 ≤ t)
    (hm : γ + R*p + 4*η*(1+R) ≤ G) : Rapid γ p t := by
  have hh := s.rate
  have hr := s.rpos
  have he : 0 < η^2/2 := by positivity
  obtain ⟨c,hc,hw⟩ := Sampling.absorb he he
  refine ⟨η,c,hh,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hw,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/η))] with n hn hn'
  intro V _ _ _ A B hn₀ ha hb
  have hl := Nat.floor_le (by positivity : 0 ≤ η*(n:ℝ))
  have hm' : margin G R η ⌊η*(n:ℝ)⌋₊ (finrank ℝ B) (finrank ℝ A) (finrank ℝ V) := by
    rw [margin,hn₀]
    linarith only [hb,mul_le_mul_of_nonneg_left ha hr.le,
      mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hl (by positivity : 0≤1+R)]
  have ha' : (finrank ℝ A:ℝ) ≤ n := by exact_mod_cast A.finrank_le.trans_eq hn₀
  apply (angle s ht hm').trans
  apply le_trans _ hn
  have hv := mul_le_mul ha' (floor_exp hh s.small hn') (pow_nonneg (sub_nonneg.mpr s.small.le) _)
    (Nat.cast_nonneg n)
  linarith only [hv,exp_pos (-(η^2/2)*(n:ℝ)),mul_nonneg (Nat.cast_nonneg n)
    (exp_pos (-(η^2/2)*(n:ℝ))).le]


end Haar

end ManovaMoments
