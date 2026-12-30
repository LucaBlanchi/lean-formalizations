module

public import Proofs.OperatorLinear
public import Proofs.ConvexLawKernelLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}
open ConvexLaw
variable {γ p ρ ε : ℝ} {m : Option ℕ} {g : ℝ → ℝ}

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F : ∀ n, Matrix (J n) (I n) ℂ} (S : Setup I J r s mode γ p)
  (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))

include S he in
theorem minorant (hf : Simple f) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (reference γ p f)) ∧
      ∀ n, z n ≤ obs (s n) (mode n) (F n) f := by
  induction hf with
  | affine a b =>
    rw [ref_affine S.limit]
    exact ⟨_,(S.density.mul_const b).const_add a,fun n =>
      (obs_affine (S.plan n) (F n) (he n) a b).ge⟩
  | @kernel c ρ hc hr =>
    obtain ⟨e,y,hy,hb,ht⟩ := S.benchmark_limit hr
    rw [(ref_form S.limit le_rfl).mul,ref_kernel S.limit hr hy]
    have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (S.density.mul ht)
    have hh := (hl.sub (S.offset_zero ρ)).const_mul c
    rw [sub_zero] at hh
    refine ⟨_,hh,?_⟩
    intro n
    rw [obs_mul]
    exact mul_le_mul_of_nonneg_left ((S.plan n).lower _ (he n)
      (S.ratio n).1 (S.dim n) hr (hb n)) hc
  | add h1 h2 ha hb =>
    obtain ⟨u,hu,hu'⟩ := ha
    obtain ⟨v,hv,hv'⟩ := hb
    rw [ref_add S.limit h1.cont h2.cont]
    exact ⟨_,hu.add hv,fun n => by rw [obs_add];exact add_le_add (hu' n) (hv' n)⟩
  | congr _ h h1 =>
    obtain ⟨u,hu,hu'⟩ := h1
    rw [←ref_eq S.limit h]
    exact ⟨u,hu,fun n => by rw [←obs_congr _ _ _ h];exact hu' n⟩

end Operator

end ManovaMoments
