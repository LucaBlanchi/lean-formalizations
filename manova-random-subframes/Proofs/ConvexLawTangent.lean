module

public import Proofs.ConvexLawSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

omit [DecidableEq ι] in
theorem weights_sub (U A B : Mat ι) (i : ι) :
    weights U (A-B) i = weights U A i - weights U B i := by
  simp [weights, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq ι] in
theorem weights_smul (U A : Mat ι) (s : ℝ) (i : ι) :
    weights U ((s:ℂ) • A) i = s * weights U A i := by
  simp [weights, Matrix.mul_smul, Matrix.smul_mul,Complex.mul_re]

theorem supporting (ha : A.PosSemidef) (U : Mat ι) (hu : U*Uᴴ=1)
    (i : ι) (v r : ℝ) (hh : ∀ j, g (ha.isHermitian.eigenvalues j) -
       v*h (ha.isHermitian.eigenvalues j) ≤ r) :
    weights U (spec ha g) i - v * weights U (spec ha h) i ≤ r := by
  have hc := spec_pos ha (f:=fun x => r-(g x - v*h x))
    (fun j => sub_nonneg.mpr (hh j))
  rw [←spec_sub,←spec_sub,←spec_smul,spec_const] at hc
  have h1 : weights U 1 i = 1 := by simp [weights,mul_eq_one_comm.mp hu]
  have hw := weights_pos U hc i
  rw [weights_sub,weights_sub,weights_smul,weights_smul,h1,mul_one] at hw
  exact sub_nonneg.mp hw

theorem tangent (ha : A.PosSemidef) (hb : B.PosSemidef) (hH : H.PosSemidef)
    (hH' : PosSemidef (spec ha h - H))
    (hm : 0 ≤ M) (hmin : ∀ y, M ≤ y → f M ≤ f y)
    (hh : ∀ j y, y ∈ Set.Icc (0:ℝ) M →
      g (ha.isHermitian.eigenvalues j) - y*h (ha.isHermitian.eigenvalues j) ≤ f y + ε) :
    test ha g - M*rt (spec ha h-H) - rt (H*B) ≤ test hb f + Fintype.card ι*ε := by
  let V := (hb.isHermitian.eigenvectorUnitary : Mat ι)
  have hv : V*Vᴴ=1 := hb.isHermitian.eigenvectorUnitary.2.2
  have hs (i : ι) :
      weights V (spec ha g) i - M*weights V (spec ha h - H) i -
        hb.isHermitian.eigenvalues i * weights V H i ≤ f (hb.isHermitian.eigenvalues i) + ε := by
    let y := hb.isHermitian.eigenvalues i
    have hc := weights_pos V hH i
    have hd := weights_pos V hH' i
    rw [weights_sub] at hd ⊢
    by_cases hle : y ≤ M
    · have he := supporting ha V hv i y (f y + ε) (fun j => hh j y ⟨hb.eigenvalues_nonneg i,hle⟩)
      linarith only [he,mul_nonneg (sub_nonneg.mpr hle) hd]
    have hm' := le_of_not_ge hle
    have he := supporting ha V hv i M (f M + ε) (fun j => hh j M ⟨hm,le_rfl⟩)
    linarith only [he,hmin y hm',mul_nonneg (sub_nonneg.mpr hm') hc]
  have he := sum_le_sum (s:=univ) (fun i _ => hs i)
  have ht : rt (H*B) = ∑ i, hb.isHermitian.eigenvalues i * weights V H i := by
    rw [rt,trace_mul_comm]
    conv_lhs => arg 1; arg 1; lhs; rw [←spec_id hb]
    exact rotate_trace _ _ _
  rw [sum_sub_distrib,sum_sub_distrib,←Finset.mul_sum,weights_sum _ _ hv,
    weights_sum _ _ hv,spec_rt,←ht,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  exact he

end ConvexLaw

end ManovaMoments
