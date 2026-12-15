module

public import Matrices.AdelicAdditiveResidueLimit

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter
open scoped Classical Topology
noncomputable section

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    {f : K → E}

def FiniteCompatible.extension (h : FiniteCompatible f) (x : FiniteAdd K) := (h.limit x).choose

theorem FiniteCompatible.congruent (h : FiniteCompatible f) (x : FiniteAdd K) :
    FiniteCongruent f x (h.extension x) := (h.limit x).choose_spec

theorem FiniteCompatible.on_diagonal (h : FiniteCompatible f) (a : K) :
    h.extension (algebraMap K (FiniteAdd K) a) = algebraMap E (FiniteAdd E) (f a) :=
  sub_eq_zero.mp (finiteLevel_zero fun m => h.congruent _ m a (by simp))

theorem FiniteCompatible.extension_congr (h : FiniteCompatible f) (m : ℕ+) (x y : FiniteAdd K)
    (hxy : x-y ∈ finiteLevel K m) : h.extension x - h.extension y ∈ finiteLevel E m := by
  obtain ⟨a,ha⟩ := finiteLevel_approx y m
  have hx := h.congruent x m a (by simpa using (finiteLevel K m).add_mem hxy ha)
  simpa using (finiteLevel E m).sub_mem hx (h.congruent y m a ha)

theorem FiniteCompatible.continuous (h : FiniteCompatible f) : Continuous h.extension := by
  apply continuous_iff_continuousAt.mpr
  intro x s hs
  obtain ⟨m,hm⟩ := finiteLevel_nhds (show (fun z => z+h.extension x) ⁻¹' s ∈ 𝓝 0 from
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hs))
  have ho : (fun y => y-x) ⁻¹' (finiteLevel K m : Set (FiniteAdd K)) ∈ 𝓝 x :=
    ((finiteLevel_open K m).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
  change h.extension ⁻¹' s ∈ 𝓝 x
  exact mem_of_superset ho (fun y hy => by simpa using hm (h.extension_congr m y x hy))

private theorem finiteLevel_smul (m : ℕ+) (x : K) :
    (m.val : K)⁻¹ * x = (m.val : ℚ)⁻¹ • x := by rw [Algebra.smul_def,map_inv₀,map_natCast]

theorem finiteCompatible_linear (g : K →ₗ[ℚ] E)
    (hg : ∀ a : 𝓞 K, g (algebraMap (𝓞 K) K a) ∈ (algebraMap (𝓞 E) E).range) :
    FiniteCompatible g := by
  intro m a b h
  rw [← map_sub,finiteLevel_diagonal] at h
  rw [← map_sub,← map_sub,finiteLevel_diagonal]
  rw [finiteLevel_smul] at h
  rw [finiteLevel_smul,← map_smul]
  obtain ⟨c,hc⟩ := h
  rw [← hc]
  exact hg c

end
end Matrices
