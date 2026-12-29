module

public import Proofs.Tower
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Set Filter Function
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {A : Set H}

lemma contract_dense {ι : Type} {l : Filter ι} (Q : ι → H →ₗ[ℂ] H)
    (hq : ∀ i x, ‖Q i x‖ ≤ ‖x‖) (hA : Dense (Submodule.span ℂ A : Set H))
    (ht : ∀ x ∈ A, Tendsto (fun i => Q i x) l (𝓝 0)) :
    ∀ x, Tendsto (fun i => Q i x) l (𝓝 0) := by
  have hs : ∀ x ∈ Submodule.span ℂ A, Tendsto (fun i => Q i x) l (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ht x hx
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simpa only [map_add, add_zero] using hx.add hy
    | smul a x _ hx => simpa only [map_smul, smul_zero] using hx.const_smul a
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, he⟩ := hA.exists_dist_lt x (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hs y hy) _ (half_pos hε)] with i hi
  have hc : dist (Q i x) (Q i y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hq _ _
  exact (dist_triangle _ (Q i y) _).trans_lt
    ((add_lt_add (hc.trans_lt he) hi).trans_eq (add_halves ε))

/-- The mass assigned to a projection by a weighted sequence of unit-ball
test vectors. The choice of positive summable weights is arbitrary. -/
def defect (a : ℕ → ℝ) (v : ℕ → H) (Q : H →ₗ[ℂ] H) : ℝ :=
  ∑' j, a j * ‖Q (v j)‖^2

lemma finite_control (hA : Dense (Submodule.span ℂ A : Set H))
    (v : ℕ → H) (hv : ∀ n, ‖v n‖ ≤ 1) (a : ℕ → ℝ) (ha : Summable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset H) (δ : ℝ), (∀ x ∈ s, x ∈ A) ∧ 0 < δ ∧
      ∀ Q : H →ₗ[ℂ] H, (∀ x, ‖Q x‖ ≤ ‖x‖) → (∀ x ∈ s, ‖Q x‖ < δ) →
        defect a v Q < ε := by
  by_contra! h
  let D := Finset A × ℕ
  let s (d : D) : Finset H := d.1.image Subtype.val
  have hex (d : D) := h (s d) (1/(d.2 + 1 : ℝ)) (by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact z.property) (by positivity)
  choose Q hq hA' he using hex
  have ht : ∀ x ∈ A, Tendsto (fun d => Q d x) atTop (𝓝 0) := by
    intro x hx
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine eventually_atTop.mpr ⟨(⟨{⟨x, hx⟩}, n⟩ : D), fun d hd => ?_⟩
    have hm : x ∈ s d := Finset.mem_image.mpr ⟨⟨x, hx⟩, hd.1 (Finset.mem_singleton_self _), rfl⟩
    rw [dist_zero_right]
    have hn' : n ≤ d.2 := hd.2
    exact (hA' d x hm).trans_le ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hn') 1)).trans hn.le)
  have hall := contract_dense Q hq hA ht
  have hlim : Tendsto (fun d => defect a v (Q d)) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ha.norm
    · intro k
      simpa using (((hall (v k)).norm.pow 2).const_mul (a k))
    · exact Eventually.of_forall fun d k => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        have hh := (hq d (v k)).trans (hv k)
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hh)
  rw [tsum_zero] at hlim
  obtain ⟨d, hd⟩ := (hlim.eventually_lt_const hε).exists
  exact hd.not_ge (he d)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- At one finite stage. In the application A consists of elementary tensors
having at least one centered factor. The action input only tests finitely
many of them, and need not bound any entire spectral measure by ε. -/
def DenseModels (i : Y → X) (F : X → Measure Torus) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℂ H)
    (A : Set H) (v : ℕ → H) (a : ℕ → ℝ),
    Dense (Submodule.span ℂ A : Set H) ∧ (∀ n, ‖v n‖ ≤ 1) ∧ Summable a ∧
    ∀ U : Set Y, IsOpen U → U.Nonempty → ∀ s : Finset H, (∀ x ∈ s, x ∈ A) →
    ∀ δ : ℝ, 0 < δ → ∃ x ∈ closure (i '' U), ∃ (S : Set Torus) (Q : H →ₗ[ℂ] H),
      SignedCarrier S ∧ (∀ z, ‖Q z‖ ≤ ‖z‖) ∧ (∀ z ∈ s, ‖Q z‖ < δ) ∧
      (F x).real Sᶜ ≤ defect a v Q

lemma dense_approx {i : Y → X} {F : X → Measure Torus}
    (h : DenseModels i F) : Approximation i F := by
  obtain ⟨H, _, _, A, v, a, hA, hv, ha, h⟩ := h
  intro U hU hne ε hε
  obtain ⟨s, δ, hs, hd, hc⟩ := finite_control hA v hv a ha hε
  obtain ⟨x, hx, S, Q, hS, hQ, hq, he⟩ := h U hU hne s hs δ hd
  exact ⟨x, hx, S, hS, he.trans_lt (hc Q hQ hq)⟩

theorem separation_proof [BaireSpace Y] {i : Y → X} (hi : Continuous i)
    {F : ℕ → X → Measure Torus} [∀ n x, IsFiniteMeasure (F n x)]
    (hF : ∀ n, WeakContinuous (F n)) (ha : ∀ n, DenseModels i (F n))
    (hn : ∀ y n k, n ≤ k → F n (i y) ≪ F k (i y)) :
    ∀ᶠ y in residual Y, Separated (Measure.sum fun n => F n (i y)) :=
  tower_proof hi hF (fun n => dense_approx (ha n)) hn

end SpectralMultiplicity
