module

public import Proofs.ConvexLawApprox
public import Proofs.ConvexLawRayMean
public import Proofs.ConvexLawTarget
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

structure Setup (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (r s : ℕ → ℝ) (mode : ℕ → Option ℕ) (γ p : ℝ) : Prop where
  plan : ∀ n, Valid (Fintype.card (I n)) (s n) (mode n)
  dim : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n)
  ratio : ∀ n, r n ∈ Set.Ioo (0:ℝ) 1
  limit : Interior γ p
  grow : Tendsto (fun n => (Fintype.card (I n):ℝ)) atTop atTop
  aspect : Tendsto r atTop (𝓝 γ)
  density : Tendsto s atTop (𝓝 p)

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


omit [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
  [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]

theorem Setup.offset_zero (ρ : ℝ) :
    Tendsto (fun n => offset ρ (Fintype.card (I n))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop S.grow

theorem Setup.inv_lt (hM : γ⁻¹ < M) : ∀ᶠ n in atTop, (r n)⁻¹ ≤ M :=
  ((S.aspect.inv₀ S.limit.hg.ne').eventually (gt_mem_nhds hM)).mono fun _ h => h.le

theorem Setup.rate_limit (ρ : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => s n*(ρ*upperRate (r n) (s n) ρ*u n) + 2*offset ρ (Fintype.card (I n)))
      atTop (𝓝 0) := by
  have hh : Tendsto (fun n => upperRate (r n) (s n) ρ) atTop (𝓝 (upperRate γ p ρ)) :=
    (upper_continuous S.limit.hg S.limit.hp S.limit.hq ρ).tendsto.comp
      (S.aspect.prodMk_nhds (S.density.prodMk_nhds tendsto_const_nhds))
  simpa using (S.density.mul ((hh.const_mul ρ).mul hu)).add ((S.offset_zero ρ).const_mul 2)

theorem Setup.benchmark_limit (hr : 0 < ρ) :
    ∃ (e : ℕ → ℝ) (y : ℝ), Benchmark γ p ρ y ∧
      (∀ n, Benchmark (r n) (s n) ρ (e n)) ∧ Tendsto e atTop (𝓝 y) := by
  obtain ⟨y,hy,hu⟩ := benchmark_exists S.limit.hg S.limit.hp S.limit.hq hr
  choose e he using fun n => (benchmark_exists (S.ratio n).1 (S.plan n).hp (S.plan n).hq hr).exists
  refine ⟨e,y,hy,he,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun n => show e n ∈ Set.Icc (0:ℝ) 1 from ⟨(he n).1,(he n).2.1.le⟩)) ?_⟩
  intro z hz h
  obtain ⟨ψ,hψ,hz'⟩ := h.tendsto_subseq
  have hs := S.density.comp hψ.tendsto_atTop
  have hg := S.aspect.comp hψ.tendsto_atTop
  have hi := hz'.mul (tendsto_const_nhds.sub (hs.mul hz') (a:=1))
  have hj := (tendsto_const_nhds.mul (tendsto_const_nhds.sub ((hs.mul hz').div hg S.limit.hg.ne')
    (a:=1)) (a:=ρ)).mul (tendsto_const_nhds.sub hz' (a:=1))
  have heq : z*(1-p*z) = ρ*(1-p*z/γ)*(1-z) :=
    tendsto_nhds_unique_of_eventuallyEq hi hj (Eventually.of_forall fun n => (he (ψ n)).2.2.2)
  apply hu
  refine closed_benchmark S.limit.hg S.limit.hp S.limit.hq hr hz ?_
  have hpos := S.limit.hg
  rw [mul_assoc,heq]
  field_simp

end ConvexLaw

end ManovaMoments
