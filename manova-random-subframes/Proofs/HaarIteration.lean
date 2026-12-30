module

public import Proofs.HaarReduce
public import Proofs.HaarMargin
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

variable {G R : ℝ} {l : ℕ}

theorem iterate (s : Setup G R L η) (j : ℕ) (hu : ‖u‖=1) (hu' : u ∈ A)
    (hj : finrank ℝ A ≤ j) (hp : margin G R η l (finrank ℝ B) (finrank ℝ A) (finrank ℝ E)) :
    mass (fail A B u L (G/L^2)) ≤ 2*j*(1-η)^l := by
  induction j generalizing E with
  | zero =>
    have hv := cut_rank hu hu'
    omega
  | succ j ih =>
    have he := sub_pos.mpr s.small
    have hn : 0 < (finrank ℝ E:ℝ) := by rw [←rest_dim hu];positivity
    obtain ⟨d,b,h,hd,hd',hb,hb',hh,hh',hw,hw',hm,hk⟩ :=
      s.thresholds hn (by positivity) (by positivity) (by positivity) hp
    rw [Nat.cast_succ,show 2*((j:ℝ)+1)*(1-η)^l =
      (1-η)^l+((1-η)^l+2*j*(1-η)^l) by ring]
    apply reduce s.low s.weight.1 hh' hd hd' hw s.rate.le s.small (by positivity) hu hu' hm
    intro C D w hw₁ hw₂ hc hd₁
    have hb₁ : (finrank ℝ D:ℝ)+2*l ≤ (b-η)*finrank ℝ (rest u) := by
      have hh₁ : (finrank ℝ D:ℝ)+1 ≤ finrank ℝ A := by exact_mod_cast hd₁
      rw [←rest_dim hu,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hk
      linarith only [hk,hh₁]
    apply reduce s.low hh s.weight.2 hb hb' hw' s.rate.le s.small (by positivity) hw₁ hw₂ hb₁
    intro C' D' w' hw₃ hw₄ hc' hd₂
    apply ih hw₃ hw₄ (by omega)
    apply s.step hp
    · exact_mod_cast hd₂.trans hc
    · exact_mod_cast (show finrank ℝ C'+1 ≤ finrank ℝ A by omega)
    exact_mod_cast (show finrank ℝ (rest w)+2=finrank ℝ E by
      have hv := rest_dim hu
      have hv' := rest_dim hw₁
      omega)


end Haar

end ManovaMoments
