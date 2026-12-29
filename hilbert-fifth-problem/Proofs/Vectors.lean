module
public import Proofs.Powers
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

theorem zsmall {V : Set G} (h : V ∈ 𝓝 (1:G)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : G) (n : ℤ), ‖(n:ℝ) • d.p x‖ < c → x^n ∈ V := by
  obtain ⟨c,p,e⟩ := d.small _ (inter_mem h (show ∀ᶠ g : G in 𝓝 1, g⁻¹ ∈ V from by
    simpa [ContinuousAt] using (continuousAt_inv (x:=(1:G))).tendsto.eventually
      (show ∀ᶠ x in 𝓝 (1:G)⁻¹, x ∈ V from by simpa)))
  refine ⟨c,p,fun x n => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  induction n using Int.negInduction with
  | nat n =>
    simp only [Int.cast_natCast,Nat.abs_cast,zpow_natCast]
    exact fun q => (e x n q).1
  | neg _ n =>
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,zpow_neg,zpow_natCast]
    exact fun q => (e x n q).2

theorem trivial {n : I → ℤ}
    (h : Tendsto (fun i => (n i:ℝ) • d.p (g i)) L (𝓝 0)) :
    Tendsto (fun i => g i ^ n i) L (𝓝 1) := by
  intro V hv
  obtain ⟨c,p,e⟩ := d.zsmall hv
  exact (h.eventually (Metric.ball_mem_nhds _ p)).mono fun i hi => e _ _ (by simpa [Metric.mem_ball] using hi)

omit [IsTopologicalGroup G] in
theorem round (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) (t : ℝ) :
    Tendsto (fun i => (⌊t*r i⌋:ℝ) • d.p (g i)) L (𝓝 (t • v)) := by
  have p := (d.cont.tendsto 1).comp a
  rw [d.one] at p
  have H := h.const_smul t
  suffices Tendsto (fun i => (⌊t*r i⌋:ℝ) • d.p (g i) - t • r i • d.p (g i)) L (𝓝 0) by
    simpa using this.add H
  rw [tendsto_iff_dist_tendsto_zero]; simp only [dist_zero_right]
  apply squeeze_zero (fun i => norm_nonneg _) _ (show Tendsto (fun i => ‖d.p (g i)‖) L (𝓝 0) by simpa using p.norm)
  intro i
  simp only [smul_smul, ← sub_smul, norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (t*r i),Int.lt_floor_add_one (t*r i)]

theorem powTransfer {n m : I → ℤ} {x : G}
    (h : Tendsto (fun i => (n i:ℝ) • d.p (g i)) L (𝓝 v))
    (k : Tendsto (fun i => (m i:ℝ) • d.p (g i)) L (𝓝 v))
    (p : Tendsto (fun i => g i ^ n i) L (𝓝 x)) :
    Tendsto (fun i => g i ^ m i) L (𝓝 x) := by
  have e : Tendsto (fun i => ((m i - n i : ℤ):ℝ) • d.p (g i)) L (𝓝 0) := by
    simp only [Int.cast_sub, sub_smul]; simpa using k.sub h
  simpa only [one_mul,zpow_sub,inv_mul_cancel_right] using (d.trivial e).mul p

variable [LocallyCompactSpace G]
theorem integrate (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) (t : ℝ) :
    ∃ x : G, Tendsto (fun i => g i ^ ⌊t*r i⌋) L (𝓝 x) := by
  obtain ⟨K,k,w⟩ := exists_compact_mem_nhds (1:G)
  obtain ⟨c,p,e⟩ := d.zsmall w
  obtain ⟨n,hn⟩ := exists_nat_gt (‖t • v‖/c)
  have np := lt_of_le_of_lt (by positivity) hn
  let u := t/n
  have l : ‖u • v‖ < c := by
    unfold u; rw [norm_smul,Real.norm_eq_abs,abs_div,Nat.abs_cast,div_mul_eq_mul_div,
      div_lt_iff₀ np]
    rw [norm_smul,Real.norm_eq_abs,div_lt_iff₀ p,mul_comm (n:ℝ)] at hn
    exact hn
  have j := d.round a h u
  let b := fun i => g i ^ ⌊u*r i⌋
  have hz : K ∈ F.map b := (j.norm.eventually (gt_mem_nhds l)).mono fun i hi => e _ _ hi
  obtain ⟨x,_,z⟩ := isCompact_iff_ultrafilter_le_nhds'.mp k (F.map b) hz
  rw [Ultrafilter.coe_map] at z
  have y : Tendsto b L (𝓝 x) := z
  refine ⟨x^(n:ℤ),d.powTransfer (n:=fun i => ⌊u*r i⌋*n) ?_ (d.round a h t) ?_⟩
  · have hh : (n:ℝ)*u = t := by unfold u;field_simp
    simpa only [Int.cast_mul,Int.cast_natCast,mul_comm _ (n:ℝ),smul_smul,hh] using j.const_smul (n:ℝ)
  · simpa only [b,zpow_mul] using y.zpow (n:ℤ)
end Probe
end Gleason
