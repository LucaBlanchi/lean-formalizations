module
public import Proofs.Conjugate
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


theorem unique {d : Probe G E} (a b : d.Flow v) : a.α = b.α := by
  let f := fun t => a.α t*(b.α t)⁻¹
  have der (t : ℝ) : HasDerivAt (fun x => d.p (f x)) 0 t := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_ultrafilter]
    intro F l
    have ca := (a.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
    have cb := (b.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
    rw [a.zero] at ca
    rw [b.zero] at cb
    have p : Tendsto f (F : Filter ℝ) (𝓝 1) := by simpa [f] using ca.mul cb.inv
    have q : Tendsto (fun u => u⁻¹ • d.p (f u)) (F : Filter ℝ) (𝓝 0) := by
      simpa only [add_neg_cancel] using d.mulVel (by simpa using cb.inv) (a.slope.mono_left l) (d.invVel cb (b.slope.mono_left l))
    have z := d.zeroVel p (tendsto_const_nhds (x:=a.α t)) q
    obtain ⟨C,hC,h⟩ := d.lip
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ (show Tendsto
        (fun u => C*‖u⁻¹ • d.p (a.α t*f u*(a.α t)⁻¹)‖) (F : Filter ℝ) (𝓝 0) by
          simpa using z.norm.const_mul C)
    intro u
    have e : f (t+u) = (a.α t*f u*(a.α t)⁻¹)*f t := by simp [f,a.add,b.add,mul_assoc]
    rw [dist_zero_right,e,norm_smul,norm_smul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
  funext t
  have e := is_const_of_deriv_eq_zero (fun t => (der t).differentiableAt) (fun t => (der t).deriv) t 0
  have y := d.injectZero (x:=f t) (e.trans (by simp [f,a.zero,b.zero,d.one]))
  exact mul_inv_eq_one.mp y

end Probe
end Gleason
