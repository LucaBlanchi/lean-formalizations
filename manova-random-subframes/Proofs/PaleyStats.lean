module

public import Proofs.Numerals
public import Proofs.PaleyHalf
public import Proofs.PaleyLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

variable {l : ℕ}

def mode (uniform : Bool) : Option ℕ := if uniform then some 0 else none

attribute [local instance] twoAtLeastTwo in
def statistic (w : Sample l) (error uniform : Bool) (ρ s : ℝ) :=
  let F := w.F s
  let y := success ρ
  Fintype.card w.I*(1/2:ℝ) *
    if error then
      if uniform then uniformErasure (rankAt l) (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-y)
      else mmseGap (1/2) ρ y F
    else
      if uniform then logLaw (1/2) (1/2) y - uniformCapacity (rankAt l) F ρ
      else capGap (1/2) (1/2) ρ y F

def coefficient (error uniform : Bool) (ρ s : ℝ) :=
  if error then multiplier ρ * B' (mode uniform) s (X ρ) else B (mode uniform) s (X ρ)

def estimator (w : Sample l) (error uniform : Bool) (ρ s : ℝ) :=
  if error then multiplier ρ * deriv (Bias.logBias (mode uniform) (w.Q s)) (X ρ)
  else Bias.logBias (mode uniform) (w.Q s) (X ρ)

theorem coefficient_cont (error uniform : Bool) (hr : 0<ρ) :
    ContinuousOn (coefficient error uniform ρ) (Set.Icc (0:ℝ) 1) := by
  cases error
  · exact continuous_B _ (X_range hr)
  exact continuousOn_const.mul (continuous_B' _ (X_range hr))

theorem coefficient_anti (error uniform : Bool) (hr : 0<ρ) :
    StrictAntiOn (coefficient error uniform ρ) (Set.Icc (0:ℝ) 1) := by
  cases error
  · exact monotone_B _ (X_range hr)
  exact fun _ h _ h' hlt =>
    mul_lt_mul_of_pos_left (monotone_B' _ (X_range hr) h h' hlt) (factor_pos hr)

theorem refine_estimate (hd : 0 < δ) (hd' : δ ≤ 1/2) (R ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (l : ℕ) (w : Sample l), N ≤ orderAt l →
      ∀ ρ ∈ Set.Icc δ R, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ e f : Bool,
      |statistic w e f ρ s-estimator w e f ρ s| ≤ ε := by
  obtain ⟨N,hN⟩ := Bias.uniform_bias hd R ε he
  refine ⟨N,?_⟩
  intro l w hn ρ hr s hs e f
  have hh : (1/2:ℝ) ∈ Set.Icc δ (1-δ) := ⟨hd',by linarith⟩
  have ht := hN w.I w.K (w.F s) _ _ _ _ (by rw [w.cols];exact hn) hh hh hr
    (reference (hd.trans_le hr.1)) (w.etf s hs)
  have he : (Fintype.card w.I:ℝ)*(1/2)=rankAt l := by
    rw [w.cols,order_eq,Nat.cast_add];ring
  obtain ⟨h0,h1,h2⟩ := ht
  obtain ⟨h2,h3⟩ := h2 _ he
  cases e <;> cases f
  · exact h0
  · exact h2
  · exact h1
  exact h3

theorem crossing (e : Bool) : ∃ ρ : ℝ, 0<ρ ∧
    coefficient e true ρ 1 < 0 ∧ 0 < coefficient e true ρ 0 := by
  suffices ∃ ρ : ℝ, 0<ρ ∧ coefficient e true ρ (1/100)=0 by
    obtain ⟨ρ,hr,he⟩ := this
    have hh := coefficient_anti e true hr
    have ht : (1/100:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    exact ⟨ρ,hr,(hh ht ⟨zero_le_one,le_rfl⟩ (by norm_num)).trans_eq he,
      he.symm.trans_lt (hh ⟨le_rfl,zero_le_one⟩ ht (by norm_num))⟩
  cases e
  · obtain ⟨x,hx,hb⟩ := fixed_zeros.1
    obtain ⟨ρ,hr,hx'⟩ := X_surj hx
    exact ⟨ρ,hr,by simp only [coefficient,mode,ite_true,ite_false,Bool.false_eq_true,hx',hb]⟩
  obtain ⟨x,hx,hb⟩ := fixed_zeros.2
  obtain ⟨ρ,hr,hx'⟩ := X_surj hx
  exact ⟨ρ,hr,by simp only [coefficient,mode,ite_true,hx',hb,mul_zero]⟩


end Paley

end ManovaMoments
