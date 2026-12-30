module
public import Proofs.Permutations.Pullback

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

open MeasureTheory Topology
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [NormalSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] {T U : X → X}

theorem spectral {V : ℕ → Type} [∀ i, Fintype (V i)]
    (a b : ∀ i, Equiv.Perm (V i)) (x : ∀ i, V i → X)
    (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U μ μ)
    (ct : Continuous T) (cu : Continuous U)
    (ht : ∀ i v, x i (a i v) = T (x i v)) (hu : ∀ i v, x i (b i v) = U (x i v))
    (he : ∀ᶠ i in atTop, expands (fun _ => ()) (a i) (b i) 256)
    (hw : ∀ f : C(X,ℝ), Tendsto (fun i => av (fun v => f (x i v))) atTop
      (𝓝 (∫ y, f y ∂μ)))
    (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 - (inner ℝ f (embed μ 1)) ^ 2 ≤ 1048576 *
      (‖f - shift hT f‖ ^ 2 + ‖f - shift hU f‖ ^ 2) := by
  let Q : Lp ℝ 2 μ → Prop := fun g =>
    ‖g‖ ^ 2 - (inner ℝ g (embed μ 1)) ^ 2 ≤ 1048576 *
      (‖g - shift hT g‖ ^ 2 + ‖g - shift hU g‖ ^ 2)
  have hc : IsClosed {g | Q g} := by
    exact isClosed_le ((continuous_id.norm.pow 2).sub
      ((continuous_id.inner continuous_const).pow 2))
      (continuous_const.mul ((((continuous_id.sub (shift hT).continuous).norm).pow 2).add
        (((continuous_id.sub (shift hU).continuous).norm).pow 2)))
  have hd : DenseRange (embed μ) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (2 : ENNReal) ≠ ⊤)
  refine hd.induction_on (p := Q) f hc ?_
  intro g
  unfold Q
  rw [embed_mean,embed_shift g hT ct,embed_shift g hU cu,← map_sub,← map_sub,
    embed_sq,embed_sq,embed_sq]
  let d : C(X,ℝ) := g - g.comp ⟨T,ct⟩
  let e : C(X,ℝ) := g - g.comp ⟨U,cu⟩
  let square := fun k : C(X,ℝ) => (⟨fun y => (k y)^2,k.continuous.pow 2⟩ : C(X,ℝ))
  refine le_of_tendsto_of_tendsto
    ((hw (square g)).sub ((hw g).pow 2))
    (tendsto_const_nhds.mul ((hw (square d)).add (hw (square e)))) ?_
  filter_upwards [he] with i hi
  have hh := finite_gap hi (fun v => g (x i v))
  simp only [ht,hu] at hh
  exact hh

end SoficEntropy.Permutations
