module

public import Proofs.ConvexLawSetup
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
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

theorem form_diff {X Y : (ℝ → ℝ) → ℝ} (hx : Form M 1 X) (hy : Form M 1 Y) :
    Form M 2 (fun f => X f-Y f) := by
  constructor
  · intro f g hf hg
    rw [hx.sub hf hg,hy.sub hf hg]
    ring
  · intro c f
    rw [hx.mul,hy.mul,mul_sub]
  intro f ε hf he hk
  linarith only [abs_sub (X f) (Y f),hx.bound hf he hk,hy.bound hf he hk]

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


theorem Setup.kernel_limit (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hr : 0 < ρ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (hh : ∀ n e, Benchmark (r n) (s n) ρ e →
      obs (s n) (mode n) (F n) (kernel ρ) ≤
        1-s n*e + s n*(ρ*upperRate (r n) (s n) ρ*u n) + offset ρ (Fintype.card (I n))) :
    Tendsto (fun n => obs (s n) (mode n) (F n) (kernel ρ)) atTop
      (𝓝 (reference γ p (kernel ρ))) := by
  obtain ⟨e,y,hy,hb,ht⟩ := S.benchmark_limit hr
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (S.density.mul ht)
  have hc := hl.sub (S.offset_zero ρ)
  have hd := hc.add (S.rate_limit ρ hu)
  rw [ref_kernel S.limit hr hy]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hc) (by simpa using hd)
    (fun n => (S.plan n).lower _ (he n) (S.ratio n).1 (S.dim n) hr (hb n)) ?_
  intro n
  linarith only [hh n _ (hb n)]

theorem Setup.base_limit (hV : ∀ n, V n*(V n)ᴴ=1)
    (hD : Tendsto (fun n => defect (r n) (V n)) atTop (𝓝 0))
    (hM : γ⁻¹ < M) (hf : ContinuousOn f (Set.Icc (0:ℝ) M)) :
    Tendsto (fun n => obs (s n) (mode n) (base (r n) (V n)) f) atTop
      (𝓝 (reference γ p f)) := by
  let X := fun n f => obs (s n) (mode n) (base (r n) (V n)) f - reference γ p f
  have H : Family M X := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [S.inv_lt hM] with n hn
    apply form_diff _ (ref_form S.limit hM.le)
    exact (S.plan n).form (fun b i => (base_bound (hV n) (S.ratio n).1 b i).trans hn)
  have hm := (inv_pos.mpr S.limit.hg).le.trans hM.le
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine ((H.kernels hm ?_ hf).2.norm.trans ?_)
  · intro ρ hr
    have hh := S.kernel_limit (F:=fun n => base (r n) (V n))
      (fun n => base_energy _ (hV n) (S.ratio n).1 (S.dim n)) hr _ hD
      (fun n e hb => (S.plan n).upperBase _ (hV n)
        (S.ratio n).1 (S.ratio n).2 (S.dim n) hr hb)
    simpa [X] using hh.sub_const (reference γ p (kernel ρ))
  simp

end ConvexLaw

end ManovaMoments
