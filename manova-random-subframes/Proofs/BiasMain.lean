module

public import Proofs.BiasLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

theorem parameter_spec (γ p ρ y : ℝ) (hg : 0 < γ) (hg' : γ < 1)
    (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ) (hb : Benchmark γ p ρ y) :
    xOf γ p ρ = weight γ p (time γ p y) ∧ xOf γ p ρ ∈ Set.Ioo 0 1 ∧
    HasDerivAt (xOf γ p) (2*xOf γ p ρ / elasticity γ p (time γ p y) / ρ) ρ ∧
    0 < deriv (xOf γ p) ρ := by
  obtain ⟨h,hh,-⟩ := coordinates hg hg' hp hq hr hb
  rw [←hh,h.x_value,h.x_deriv.deriv]
  exact ⟨rfl,⟨h.w,h.x⟩,h.x_deriv,div_pos
    (div_pos (mul_pos two_pos h.w) (zero_lt_one.trans_le h.elasticity_ge)) h.rate⟩

theorem determinant_spec (F : Matrix κ ι ℂ) (γ : ℝ) (hf : ETF γ F)
    (hg : 0 < γ) (hg' : γ < 1) (hn : 1 < Fintype.card ι)
    (x : ℝ) (hx : x ∈ Set.Ioo 0 1) (m : Option ℕ) :
    let Q := phase γ (gram γ F)
    IsHermitian (square Q) ∧ 0 < (1-(x:ℂ) • square Q).det ∧
    DifferentiableAt ℝ (logBias m Q) x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := (hf.frame hg hg' hn).phases
  refine ⟨h.square_hermitian,?_,(h.derivative m hx.1 hx.2).differentiableAt⟩
  let M := (1-(x:ℂ) • square (phase γ (gram γ F)))
  have he : Mᴴ=M := by simp [M,h.square_hermitian.eq]
  have hc : conj M.det=M.det := by rw [←Complex.star_def,←det_conjTranspose,he]
  refine Complex.pos_iff.mpr ⟨?_,?_⟩
  · rw [h.det]
    exact prod_pos fun i _ => h.root_pos hx.1.le hx.2 i
  have hu := congrArg Complex.im hc
  rw [Complex.conj_im] at hu
  change 0=M.det.im
  linarith

theorem uniform_bias (hd : 0 < δ) (R ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix κ ι ℂ) (γ p ρ y : ℝ), N ≤ Fintype.card ι →
    γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) → ρ ∈ Set.Icc δ R →
    Benchmark γ p ρ y → ETF γ F →
    let Q := phase γ (gram γ F)
    let x := xOf γ p ρ
    |Fintype.card ι*p*capGap γ p ρ y F - logBias none Q x| ≤ ε ∧
    |Fintype.card ι*p*mmseGap p ρ y F - ρ*deriv (xOf γ p) ρ*deriv (logBias none Q) x| ≤ ε ∧
    ∀ k : ℕ, (Fintype.card ι:ℝ)*p=k →
    |Fintype.card ι*p*(logLaw γ p y - uniformCapacity k F ρ) - logBias (some k) Q x| ≤ ε ∧
    |Fintype.card ι*p*(uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-y)) -
      ρ*deriv (xOf γ p) ρ*deriv (logBias (some k) Q) x| ≤ ε := by
  obtain ⟨a,-,-,hbox⟩ := uniform_box hd R
  obtain ⟨N,hN⟩ := remainder a he
  refine ⟨max N 2,?_⟩
  intro ι κ _ _ _ _ F γ p ρ y hn hg hp hr hb hf
  have h := hbox γ p ρ y hg hp hr hb
  have hl : 1 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨-,hs,hy⟩ := coordinates h.g h.gc h.prob h.q (hd.trans_le hr.1) hb
  have hh (m : Option ℕ) (hm : admissible (Fintype.card ι) p m) :
      |Fintype.card ι*p*(logLaw γ p y - capStat m p F ρ) -
        logBias m (phase γ (gram γ F)) (xOf γ p ρ)| ≤ ε ∧
      |Fintype.card ι*p*(errStat m p F ρ - (1-y)) -
        ρ*deriv (xOf γ p) ρ*deriv (logBias m (phase γ (gram γ F))) (xOf γ p ρ)| ≤ ε := by
    let u : Scenario a :=
      {I:=ι,K:=κ,γ:=γ,p:=p,t:=time γ p y,m:=m,F:=F,
       large:=hl,etf:=hf,box:=h,law:=hm}
    have hu := hN u (le_trans (le_max_left _ _) hn)
    dsimp only [u,Scenario.x,Scenario.Q,Scenario.P] at hu
    rw [logGap_eq h.prob,errGap,←h.x_value,hs,hy] at hu
    exact hu
  have h0 := hh none (by intro k hk;contradiction)
  refine ⟨h0.1,h0.2,?_⟩
  intro k hk
  have ht := hh (some k) (fun l he => hk.trans (by rw [Option.some.inj he]))
  rw [capStat,errStat] at ht
  dsimp only [realAvg] at ht
  rw [uniformCapacity,uniformErasure,←hk]
  exact ht


end Bias

end ManovaMoments
