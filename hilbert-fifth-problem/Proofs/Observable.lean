module
public import Proofs.Gauge
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

structure Sensor (U : Set G) where
  f : G → ℝ
  B : ℝ
  pos : 0 < B
  one : 0 < f 1
  off : ∀ x ∉ (closure U)^3, f x = 0
  bnd : ∀ q x, |f (q*x) - f x| ≤ B * norm U q
  flat : ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝 (1:G), ∀ x ∈ K, ∀ q,
      |f (q*(h*x))-f (h*x)-(f (q*x)-f x)| ≤ ε * norm U q

theorem sensor (u : Window U) (s : Isolated U) : Nonempty (Sensor U) := by
  let _ := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨W,c,i,t⟩ := exists_compact_subset u.openSet u.one
  have b : 0 < μ.real W := ENNReal.toReal_pos
    (μ.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp i)).ne' c.measure_lt_top.ne
  obtain ⟨a,p,h⟩ := wordBarrier u s
  have z : Cut U univ (norm U) a :=
    ⟨p,fun _ _ => by unfold norm;positivity,fun g _ => ⟨mem_univ _,norm_sym u.sym _⟩,
      fun l _ e => by by_contra v;exact e.not_ge (h l v)⟩
  let r := ramp U univ (norm U) a
  refine ⟨⟨avg W r,μ.real W/a,div_pos b p,?_,?_,?_,?_⟩⟩
  · have eq : avg W r 1 = μ.real W := by
      unfold avg
      rw [one_smul]
      have m : Set.EqOn r (fun _ => 1) W := fun _ e => z.flat (t e)
      rw [setIntegral_congr_fun c.measurableSet m,setIntegral_const,smul_eq_mul,mul_one]
    exact eq.symm ▸ b
  · exact fun x hx => vanish c t u.sym _ z.off (fun e => hx (Set.pow_subset_pow_left subset_closure e))
  · intro q x
    rw [diff c _ z.high (z.borel u.openSet)]
    have v := norm_setIntegral_le_of_norm_le_const (c.smul x).measure_lt_top
      (μ:=μ) (f:=fun y => r (q*y)-r y) (C:=norm U q/a)
      (fun y _ => by simpa [r] using z.lip q (mem_univ _) y)
    rw [Real.norm_eq_abs,size] at v
    exact v.trans_eq (by ring)
  intro K k ε he
  filter_upwards [translation k c (mul_pos he p)] with g e x hx q
  rw [diff c _ z.high (z.borel u.openSet),diff c _ z.high (z.borel u.openSet)]
  have m := z.borel u.openSet
  exact (e x hx (fun y => r (q*y)-r y)
    ((m.comp (continuous_const.mul continuous_id).measurable).sub m)
    _ (z.lip q (mem_univ _))).trans_eq (by field_simp)

variable (d : Sensor U)
omit [LocallyCompactSpace G] [T2Space G] in
theorem Sensor.cont (u : Window U) (d : Sensor U) : Continuous d.f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have t : Tendsto (fun y => y*x⁻¹) (𝓝 x) (𝓝 (1:G)) := by
    simpa [ContinuousAt] using (continuousAt_id (x:=x)).mul_const x⁻¹
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [((tend_norm u).comp t).eventually (gt_mem_nhds (div_pos he d.pos))] with y hy
  rw [Real.dist_eq]
  have k := d.bnd (y*x⁻¹) x
  rw [inv_mul_cancel_right] at k
  exact k.trans_lt ((lt_div_iff₀' d.pos).mp hy)
end Gleason
