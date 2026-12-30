module
public import Proofs.Raj.Bins
public import Proofs.Raj.PickLaw

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}

def balanced (μ : Measure Shift) (Y : Fin k → Set Shift) :=
   (∀ i, MeasurableSet (Y i) ∧ μ.real (Y i) = 1/(k:ℝ)) ∧
   Pairwise (Disjoint on Y) ∧ ⋃ i, Y i = Set.univ

lemma uniform_pick (h : Law ρ μ) (hd : Fades ρ) (hk : 0 < k)
    (ha : ∀ i, MeasurableSet {x | a x = i}) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Fin k → Set Shift, balanced μ Y ∧ ∀ i j n,
      |μ.real (Y i ∩ rotate n ⁻¹' Y j) - ideal i j (μ.real (hit a n))| < ε := by
  let d (m : ℕ) := m+1
  let σ (m : ℕ) := μ.map (pick a (d m))
  have hs (m : ℕ) : IsProbabilityMeasure (σ m) :=
    (Measure.isProbabilityMeasure_map_iff (pick_meas ha _).aemeasurable).mpr inferInstance
  have hn (m : ℕ) : NullSingletonClass (σ m) := pick_null h hd ha (Nat.succ_pos m)
  let c (m : ℕ) := Classical.choice (cuts (σ m) hk)
  let Y (m : ℕ) := fun i => pick a (d m) ⁻¹' (c m).bin i
  have good (m : ℕ) : balanced μ (Y m) := by
    refine ⟨fun i => ⟨pick_meas ha _ ((c m).measurable i),?_⟩,
      fun i j h => Disjoint.preimage _ ((c m).disj h),?_⟩
    · have e := (c m).size i
      change (μ.map (pick a (d m))).real ((c m).bin i) = _ at e
      rw [Measure.real,Measure.map_apply (pick_meas ha _)
        ((c m).measurable _)] at e
      exact e
    · unfold Y; rw [← Set.preimage_iUnion,(c m).cover,Set.preimage_univ]
  suffices ∀ᶠ m in atTop, ∀ i j n,
      |μ.real (Y m i ∩ rotate n ⁻¹' Y m j) - ideal i j (μ.real (hit a n))| < ε by
    obtain ⟨m,hm⟩ := this.exists; exact ⟨Y m,good m,hm⟩
  simp only [eventually_all]
  intro i j
  by_contra ht
  simp only [eventually_atTop,not_exists,not_forall,not_lt] at ht
  choose f hf n H using ht
  let α (m : ℕ) := μ.real (hit a (n m))
  have hα (m : ℕ) : α m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,by simpa only [probReal_univ] using measureReal_mono (μ:=μ) (Set.subset_univ (hit a (n m)))⟩
  obtain ⟨b,hb,g,hg,hl⟩ := isCompact_Icc.tendsto_subseq hα
  obtain ⟨π,l,hl',hu⟩ := CompactSpace.tendsto_subseq
    (fun m => pairLaw μ ha (d (f (g m))) (n (g m)))
  let r := g ∘ l
  have hr : Tendsto r atTop atTop := hg.tendsto_atTop.comp hl'.tendsto_atTop
  have hp : Tendsto (d ∘ f ∘ r) atTop atTop := tendsto_atTop_mono
    (fun m => (hf (r m)).trans (Nat.le_succ _)) hr
  have ht' : Tendsto (fun m => μ.real (hit a (n (r m)))) atTop (𝓝 b) :=
    hl.comp hl'.tendsto_atTop
  have e := identify h hd hp (n ∘ r) ha hb ht' hu
  have q := bins_limit (invariant h) ha hb e (n:=n ∘ r) (p:=d ∘ f ∘ r) hu
    (fun m => c (f (r m))) i j
  have z : Continuous (ideal i j) := by unfold ideal;fun_prop
  have u := (q.sub ((z.tendsto b).comp ht')).abs
  rw [sub_self,abs_zero] at u
  obtain ⟨m,hm⟩ := (u.eventually (gt_mem_nhds hε)).exists
  apply not_lt_of_ge (H (r m))
  unfold Y
  rw [← pair_box μ ha _ _ _ _ ((c _).measurable _) ((c _).measurable _)]
  exact hm

end SpectralMultiplicity.Raj
