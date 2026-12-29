module

public import Proofs.Signs

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Function Finset MeasureTheory Measure

variable {P : Type} {L : AddSubgroup Torus} {u : P → Torus} {w : P → ℕ}

/-- Pure rotations excluded, but arbitrary angular offset in L allowed. -/
def carrier (L : AddSubgroup Torus) (u : P → Torus) (w : P → ℕ) : Set Torus :=
  ⋃ n : ℕ, ⋃ l : L, ⋃ e : Fin (n+1) → Bool,
    (fun x => l.val + frequency u w x e) '' {x | Injective x}

lemma carrier_disjoint (hi : IndependentMod L u) (hw : ∀ t, 0 < w t)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) :
    Disjoint ((fun t => q • t) '' carrier L u w)
      ((fun t => r • t) '' carrier L u w) := by
  apply Set.disjoint_left.mpr
  rintro t ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  simp only [carrier, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred] at hx hy
  obtain ⟨n, a, e, X, hX, rfl⟩ := hx
  obtain ⟨k, b, f, Y, hY, rfl⟩ := hy
  simp only [smul_add] at he
  apply hne
  refine (signed_proof hi hq hr hw hX hY (e := e) (f := f) ?_).1
  have he' : q • frequency u w X e - r • frequency u w Y f = r • b.val - q • a.val := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← he, add_comm]
  rw [he']
  exact L.sub_mem (L.nsmul_mem b.property _) (L.nsmul_mem a.property _)

lemma measurable_sigmaCompact {S : Set Torus} (h : IsSigmaCompact S) :
    MeasurableSet S := by
  obtain ⟨K, hK, rfl⟩ := h
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

variable [TopologicalSpace P] [T2Space P] [CompactSpace P] [SecondCountableTopology P]

lemma charts (n : ℕ) : IsSigmaCompact {x : Fin n → P | Injective x} := by
  have he : {x : Fin n → P | Injective x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {x : Fin n → P | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter, Injective]
    exact ⟨fun h i j hn he => hn (h he), fun h i j he => by_contra fun hn => h i j hn he⟩
  have ho : IsOpen {x : Fin n → P | Injective x} := by
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  let _ := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

lemma carrier_sigmaCompact (hc : Countable L) (hu : Continuous u) (hw : Continuous w) :
    IsSigmaCompact (carrier L u w) := by
  unfold carrier
  refine isSigmaCompact_iUnion _ fun n => isSigmaCompact_iUnion _ fun l =>
    isSigmaCompact_iUnion _ fun e => IsSigmaCompact.image ?_ (charts (n+1))
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  exact ((hw.comp (continuous_apply i)).smul (hu.comp (continuous_apply i))).zsmul (sign (e i))

/-- The nonrotation part has mutually singular powers, even when comparing
two different measures on this same signed-sum carrier. -/
theorem carrier_proof (hc : Countable L) (hi : IndependentMod L u)
    (hu : Continuous u) (hw : Continuous w) (hp : ∀ t, 0 < w t)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    {μ ν : Measure Torus} (hμ : μ (carrier L u w)ᶜ = 0)
    (hν : ν (carrier L u w)ᶜ = 0) :
    μ.map (fun x => q • x) ⟂ₘ ν.map (fun x => r • x) := by
  let S := (fun t => q • t) '' carrier L u w
  have hS : MeasurableSet S :=
    measurable_sigmaCompact (IsSigmaCompact.image (by fun_prop) (carrier_sigmaCompact hc hu hw))
  refine ⟨Sᶜ, hS.compl, ?_, ?_⟩
  · rw [Measure.map_apply (by fun_prop) hS.compl]
    exact measure_mono_null (fun x hx he => hx ⟨x, he, rfl⟩) hμ
  · rw [compl_compl, Measure.map_apply (by fun_prop) hS]
    exact measure_mono_null (fun x hx he =>
      Set.disjoint_left.mp (carrier_disjoint hi hp hq hr hne) hx ⟨x, he, rfl⟩) hν

end SpectralMultiplicity
