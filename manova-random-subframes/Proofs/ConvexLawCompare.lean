module

public import Proofs.ConvexLawClip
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

structure Support (f h : ℝ → ℝ) (M ε K : ℝ) : Prop where
  bound : 0 ≤ K
  beyond : ∀ y, M+2 ≤ y → f (M+2) ≤ f y
  range : ∀ x ∈ Set.Icc (0:ℝ) M, h x ∈ Set.Icc (0:ℝ) K
  approx : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ y ∈ Set.Icc (0:ℝ) (M+2),
    f x + x * h x - y * h x ≤ f y + ε

theorem compare (ha : A.PosSemidef) (hb : B.PosSemidef) (Z : Mat ι)
    (X : Matrix κ ι ℂ) (d : κ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, d i < 1 → ∀ j, X i j = 0)
    (hB : B-Xᴴ*X = Z + (t:ℂ) • A) (hl : PosSemidef (B-Xᴴ*X)) (ht : t ≤ 1)
    (hm : 0 ≤ M) (he : ∀ i, ha.isHermitian.eigenvalues i ≤ M)
    (hs : Support f h M ε K) :
    test ha f - rt (spec ha h * Z) ≤ test hb f + Fintype.card ι*ε +
      ((M+2)*K+1) * ∑ i, d i := by
  let S := spec ha (fun x => Real.sqrt (h x))
  have hr (i : ι) := hs.range _ ⟨ha.eigenvalues_nonneg i,he i⟩
  have hp := spec_pos ha (f:=h) (fun i => (hr i).1)
  have hS : Sᴴ = S := (rotate_star _ _).eq
  have hh : S*S = spec ha h := by
    unfold S
    rw [spec_mul]
    unfold spec
    simp only [Real.mul_self_sqrt (hr _).1]
  have hK : PosSemidef ((K:ℂ) • (1:Mat ι) - Sᴴ*S) := by
    rw [hS,hh,←spec_const ha,spec_sub]
    exact spec_pos ha (fun i => sub_nonneg.mpr (hr i).2)
  obtain ⟨D,hD,hD',hd1,hd2⟩ := clip S X d hd hx hs.bound hK
  rw [hS,hh] at hD' hd1
  have ht1 := tangent (g:=fun x => f x+x*h x) ha hb hD hD' (by linarith : 0 ≤ M+2)
    hs.beyond (fun i => hs.approx _ ⟨ha.eigenvalues_nonneg i,he i⟩)
  have ht2 := trace_pos_mul hD' hl
  rw [Matrix.sub_mul,Matrix.mul_sub D,hB,Matrix.mul_add,Matrix.mul_smul,rt_sub,rt_add,
    rt_smul,rt_sub] at ht2
  have hA : rt (spec ha h*A) = ∑ i, ha.isHermitian.eigenvalues i*h (ha.isHermitian.eigenvalues i) := by
    rw [rt,trace_mul_comm]
    conv_lhs => arg 1; arg 1; lhs; rw [←spec_id ha]
    rw [spec_mul,←rt,spec_rt]
    rfl
  have heq : test ha (fun x => f x + x*h x) = test ha f + rt (spec ha h*A) := by
    rw [hA,test,test,sum_add_distrib]
  rw [heq] at ht1
  linarith only [ht1,ht2,mul_le_mul_of_nonneg_left hd1 (show 0 ≤ M+2 by linarith),
    hd2,mul_nonneg (sub_nonneg.mpr ht) (trace_pos_mul hp ha)]

end ConvexLaw

end ManovaMoments
