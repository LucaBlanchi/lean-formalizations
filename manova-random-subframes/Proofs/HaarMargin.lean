module

public import Proofs.HaarBudget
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

variable {G R k m n l : ℝ}

def margin (G R η l m k n : ℝ) :=
  m+R*k+2*l*(1+R) ≤ (G-η*(1+R))*n

theorem Setup.thresholds (s : Setup G R L η) (hn : 0 < n) (hl : 0 ≤ l)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hp : margin G R η l m k n) :
    ∃ d b h : ℝ, 0 < d ∧ d < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < h ∧ h ≤ 1 ∧
      d ≤ L^2*(G/L^2)*(1-h*(1-d)) ∧ b ≤ L^2*h*(1-G/L^2*(1-b)) ∧
      m+2*l ≤ (d-η)*n ∧ k-1+2*l ≤ (b-η)*(n-1) := by
  let d := (m+2*l)/n+η
  let b := (k+2*l)/n+η
  have he := s.rate
  have hd : 0 < d := by unfold d;positivity
  have hb : 0 < b := by unfold b;positivity
  have hdn : (d-η)*n = m+2*l := by unfold d;rw [add_sub_cancel_right,div_mul_cancel₀ _ hn.ne']
  have hbn : (b-η)*n = k+2*l := by unfold b;rw [add_sub_cancel_right,div_mul_cancel₀ _ hn.ne']
  have hw : d+R*b ≤ G := by
    apply le_of_mul_le_mul_right _ hn
    unfold margin at hp
    linarith only [hdn,congrArg (fun z => R*z) hbn,hp]
  obtain ⟨hd',hb',h,hh,hh',hw',hw''⟩ := s.weights hd hb hw
  exact ⟨d,b,h,hd,hd',hb,hb',hh,hh',hw',hw'',hdn.ge,by linarith only [hb',he,hbn]⟩

theorem Setup.step (s : Setup G R L η) (hp : margin G R η l m k n)
    {m' k' n' : ℝ} (hm : m'+1 ≤ m) (hk : k'+1 ≤ k) (hn : n'+2=n) :
    margin G R η l m' k' n' := by
  unfold margin at *
  subst n
  linarith only [hp,hm,mul_le_mul_of_nonneg_left hk s.rpos.le,s.lt,s.more,s.rate,
    mul_pos s.rate s.rpos]


end Haar

end ManovaMoments
