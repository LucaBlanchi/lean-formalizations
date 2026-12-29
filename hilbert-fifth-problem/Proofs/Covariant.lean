module
public import Proofs.Average
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical InnerProductSpace Module
open scoped Pointwise ENNReal RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μ" => (Measure.haar : Measure G)

structure Action (G E : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G → E ≃ₗᵢ[ℝ] E
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  cont : Continuous fun p : G × E => act p.1 p.2


namespace Action
variable (π : Action G E)
def orb (z : E) (g : G) := π.act g z
omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
theorem co (z : E) : Continuous (π.orb z) := π.cont.comp (continuous_id.prodMk continuous_const)

theorem covariant (z : E) (g : G) (x : E) :
    cov (π.orb z) (π.act g x) = π.act g (cov (π.orb z) x) := by
  let v := π.orb z
  have c := π.co z
  have i : Integrable (fun k => ⟪v k,x⟫ • v k) μ :=
    ((c.inner continuous_const).smul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : E →L[ℝ] E := (π.act g).toLinearIsometry.toContinuousLinearMap
  rw [cov_apply c,cov_apply c,← integral_mul_left_eq_self _ g]
  change _ = L _
  rw [← L.integral_comp_comm i]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change ⟪π.act (g*t) z,π.act g x⟫ • π.act (g*t) z =
    π.act g (⟪π.act t z,x⟫ • π.act t z)
  rw [π.mul,(π.act g).inner_map_map,map_smul]

theorem detect {z : E} {h : G} (m : π.act h z ≠ z) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧
      (∀ g : G, ∀ x ∈ V, π.act g x ∈ V) ∧ ∃ x ∈ V, π.act h x ≠ x := by
  let T := cov (π.orb z)
  let w := z - π.act h z
  have hc : IsCompactOperator T := cov_compact (π.co z)
  have hs : T.toLinearMap.IsSymmetric := cov_sym (π.co z)
  have nn : T w ≠ 0 := by
    apply cov_ne (π.co z)
    simp only [orb,π.one,w,inner_sub_right]
    intro he
    have e : ⟪w,w⟫ = 0 := by
      unfold w
      rw [inner_sub_left,inner_sub_right,inner_sub_right,(π.act h).inner_map_map,
        real_inner_comm (π.act h z)]
      linarith [real_inner_comm z (π.act h z)]
    exact m (sub_eq_zero.mp (inner_self_eq_zero.mp e)).symm
  let V := fun t : ℝ => End.eigenspace T.toLinearMap t
  by_contra! no
  apply nn
  suffices hh : T w ∈ (⨆ t, V t)ᗮ by
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hh
    exact hh
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  refine Submodule.iSup_induction V (motive := fun x => ⟪T w,x⟫ = 0) hx ?_
    (by simp) (fun u v a b => by rw [inner_add_right,a,b,add_zero])
  intro t y hy
  have eq : T y = t • y := End.mem_eigenspace_iff.mp hy
  change ⟪T.toLinearMap w,y⟫ = 0
  rw [hs w y]
  change ⟪w,T y⟫ = 0
  rw [eq,real_inner_smul_right]
  by_cases p : t = 0
  · simp [p]
  have fd := ContinuousLinearMap.finite_dimensional_eigenspace hc t p
  have a : ∀ g : G, ∀ v ∈ V t, π.act g v ∈ V t := by
    intro g v hv
    have k : T v = t • v := End.mem_eigenspace_iff.mp hv
    apply End.mem_eigenspace_iff.mpr
    change cov (π.orb z) _ = _
    rw [π.covariant]
    change π.act g (T v) = _
    rw [k,map_smul]
  have ey := no (V t) fd a y hy
  have e := (π.act h).inner_map_map z y
  rw [ey] at e
  simp [w,inner_sub_left,e]
end Action
end Gleason
