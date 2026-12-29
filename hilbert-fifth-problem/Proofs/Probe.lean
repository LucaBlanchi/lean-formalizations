module
public import Proofs.Readout
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

structure Probe (G E : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : G → E
  cont : Continuous p
  one : p 1 = 0
  lip : ∃ C : ℝ, 0 < C ∧ ∀ g h : G, ‖p (g*h)-p h‖ ≤ C*‖p g‖
  flat : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1:G), ∀ q,
    ‖p (q*h)-p h-p q‖ ≤ ε*‖p q‖
  small : ∀ V ∈ 𝓝 (1:G), ∃ c : ℝ, 0 < c ∧
    ∀ (g : G) (n : ℕ), n*‖p g‖ < c → g^n ∈ V

omit [LocallyCompactSpace G] in
theorem read (u : Window U) (s : Isolated U) (d : Sensor U) :
    ∃ I : Finset G, Nonempty (Probe G (I → ℝ)) := by
  obtain ⟨I,c,hc,h⟩ := d.detect u s
  let p : G → I → ℝ := fun g x => d.f (g*x.val)-d.f x.val
  have b (q : G) : c * norm U q ≤ ‖p q‖ := by
    by_cases ne : q = 1
    · simp [ne,norm_one u.one]
    obtain ⟨x,hx,k⟩ := h q ne
    exact k.trans (norm_le_pi_norm (p q) ⟨x,hx⟩)
  have f := d.cont u
  refine ⟨I,⟨⟨p,by unfold p; fun_prop, by ext; simp [p],?_,?_,?_⟩⟩⟩
  · refine ⟨d.B/c,div_pos d.pos hc,fun g h => ?_⟩
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (div_pos d.pos hc).le (norm_nonneg _))).mpr
    intro x
    have q := (d.bnd g (h*x.val)).trans (show d.B*norm U g ≤ d.B/c*‖p g‖ from
      calc
        _ = d.B/c*(c * norm U g) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (b g) (div_pos d.pos hc).le)
    simpa [p,Real.norm_eq_abs,mul_assoc] using q
  · intro ε he
    filter_upwards [d.flat I I.finite_toSet.isCompact _ (mul_pos he hc)] with g e q
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    have l := (e x x.property q).trans (show ε*c*norm U q ≤ ε*‖p q‖ by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b q) he.le)
    simpa [p,Real.norm_eq_abs,mul_assoc] using l
  intro V hv
  obtain ⟨a,ha,v⟩ := power_small u s hv
  refine ⟨c*a,mul_pos hc ha,fun g n hn => v g n ?_⟩
  apply lt_of_mul_lt_mul_left _ hc.le
  rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left (b g) (Nat.cast_nonneg (α:=ℝ) n)).trans_lt hn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Probe
variable (d : Probe G E)
omit [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup G] in
theorem small_one {V : Set G} (h : V ∈ 𝓝 (1:G)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, ‖d.p g‖ < c → g ∈ V := by
  obtain ⟨c,p,r⟩ := d.small V h
  exact ⟨c,p,fun g t => by simpa using r g 1 (by simpa)⟩

omit [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup G] in
theorem tend {ι : Type*} {l : Filter ι} {g : ι → G} (h : Tendsto (fun i => d.p (g i)) l (𝓝 0)) :
    Tendsto g l (𝓝 1) := by
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨c,p,r⟩ := d.small_one hv
  exact (h.eventually (Metric.ball_mem_nhds _ p)).mono fun i hi => r _ (by simpa [Metric.mem_ball] using hi)

omit [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem injectZero {x : G} (h : d.p x = 0) : x = 1 := by
  by_contra e
  obtain ⟨c,p,r⟩ := d.small_one (isOpen_compl_singleton.mem_nhds (show (1:G) ∈ ({x} : Set G)ᶜ from
    fun t => e (Eq.symm t)))
  exact r x (by simpa [h]) rfl
end Probe
end Gleason
