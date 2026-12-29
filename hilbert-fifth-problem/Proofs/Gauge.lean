module
public import Proofs.Escape
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

omit [LocallyCompactSpace G] in
theorem tiny (u : Window U) (s : Isolated U) {V : Set G} (h : V ∈ 𝓝 (1:G)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, norm U g < c → g ∈ V := by
  obtain ⟨j,hj,b⟩ := uniform u s h
  refine ⟨1/(j:ℝ),by positivity,fun g l => ?_⟩
  by_contra x
  obtain ⟨i,hi,k⟩ := b g x
  have t := Nat.sInf_le (s:={i : ℕ | g^i ∉ U}) (m:=i) (fun e => k (in_triple u.one e))
  have p := at_exit (show ∃ i : ℕ, g^i ∉ U from ⟨i,fun e => k (in_triple u.one e)⟩)
  have f : 0 < powerExit U g := Nat.pos_of_ne_zero (fun e => p (by rw [e,pow_zero];exact u.one))
  exact l.not_ge (one_div_le_one_div_of_le (by exact_mod_cast f) (by exact_mod_cast t.trans hi))

omit [LocallyCompactSpace G] [T2Space G] in
theorem tend_norm (u : Window U) : Tendsto (norm U) (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have ha : ∀ᶠ g : G in 𝓝 1, ∀ i ∈ Finset.range n, g^i ∈ U := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact (continuousAt_id.pow i).eventually (u.openSet.mem_nhds (by simp [u.one]))
  filter_upwards [ha] with g hg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold norm;positivity : 0 ≤ norm U g)]
  by_cases h : ∃ i : ℕ, g^i ∉ U
  · have l : n ≤ powerExit U g := by
      by_contra! p
      exact at_exit h (hg _ (Finset.mem_range.mpr p))
    have z := hn.trans_le (Nat.cast_le.mpr l)
    unfold norm
    exact (div_lt_iff₀ (lt_trans (by positivity) z)).mpr (by
      rw [mul_comm];exact (div_lt_iff₀ he).mp z)
  · have t : {i : ℕ | g^i ∉ U} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => h ⟨i,hi⟩
    simpa [norm,powerExit,t] using he

omit [LocallyCompactSpace G] in
theorem power_small (u : Window U) (s : Isolated U) {V : Set G} (hv : V ∈ 𝓝 (1:G)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (n : ℕ), n * norm U g < c → g^n ∈ V := by
  obtain ⟨j,hj,b⟩ := compare u s (inter_mem hv (u.openSet.mem_nhds u.one)) inter_subset_right
  refine ⟨1/j,by positivity,fun g n l => ?_⟩
  by_cases h : g = 1
  · simpa [h] using mem_of_mem_nhds hv
  obtain ⟨p,q⟩ := b g h
  have e : (n:ℝ) * norm (V ∩ U) g < 1 := by
    have := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith [(lt_div_iff₀ hj).mp l]
  unfold norm at e
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ p,one_mul] at e
  exact (before (U:=V ∩ U) (by exact_mod_cast e : n < powerExit (V ∩ U) g)).1
end Gleason
