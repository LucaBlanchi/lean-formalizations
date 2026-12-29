module
public import Proofs.Rescale
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Probe
variable (d : Probe G E)
variable {I : Type} {F : Ultrafilter I} {g : I → G} {r : I → ℝ} {v : E}
local notation "L" => (F : Filter I)

variable [LocallyCompactSpace G] [T2Space G] [FiniteDimensional ℝ E]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem mul_zpow_mul_inv (x y : G) (n : ℤ) : (x*y*x⁻¹)^n = x*y^n*x⁻¹ :=
  (map_zpow (MulAut.conj x) y n).symm

theorem nearVel {y : I → G} (a : Tendsto g L (𝓝 1)) (b : Tendsto y L (𝓝 1))
    (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    Tendsto (fun i => r i • d.p (y i*g i*(y i)⁻¹)) L (𝓝 v) := by
  apply normalize
  intro c t w tc tw
  have p := d.integrateFlow a (show Tendsto (fun i => (c i*r i) • d.p (g i)) L (𝓝 (t • v))
    by simpa only [smul_smul] using tc.smul h)
  have by' : Tendsto (fun i => y i*g i*(y i)⁻¹) L (𝓝 1) := by simpa using (b.mul a).mul b.inv
  have q := d.integrateFlow by'
    (show Tendsto (fun i => (c i*r i) • d.p (y i*g i*(y i)⁻¹)) L (𝓝 w)
      by simpa only [smul_smul] using tw)
  obtain ⟨f,tf⟩ := p
  obtain ⟨k,tk⟩ := q
  have e : k.α = f.α := by
    funext x
    apply tendsto_nhds_unique (tk x)
    simpa only [mul_zpow_mul_inv,inv_one,mul_one,one_mul] using (b.mul (tf x)).mul b.inv
  have z := k.slope;rw [e] at z
  exact tendsto_nhds_unique z f.slope

theorem zeroVel {y : I → G} {x : G} (a : Tendsto g L (𝓝 1)) (b : Tendsto y L (𝓝 x))
    (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 0)) :
    Tendsto (fun i => r i • d.p (y i*g i*(y i)⁻¹)) L (𝓝 0) := by
  apply normalize
  intro c t w tc tw
  have by' : Tendsto (fun i => y i*g i*(y i)⁻¹) L (𝓝 1) := by simpa using (b.mul a).mul b.inv
  obtain ⟨k,tk⟩ := d.integrateFlow by'
    (show Tendsto (fun i => (c i*r i) • d.p (y i*g i*(y i)⁻¹)) L (𝓝 w)
      by simpa only [smul_smul] using tw)
  have e (u : ℝ) : k.α u = 1 := by
    apply tendsto_nhds_unique (tk u)
    have z := d.round a
      (show Tendsto (fun i => (c i*r i) • d.p (g i)) L (𝓝 0)
        by simpa only [smul_smul,smul_zero] using tc.smul h) u
    rw [smul_zero] at z
    simpa only [mul_zpow_mul_inv,mul_one,mul_inv_cancel] using (b.mul (d.trivial z)).mul b.inv
  apply tendsto_nhds_unique k.slope
  simp [e,d.one]

end Probe
end Gleason
