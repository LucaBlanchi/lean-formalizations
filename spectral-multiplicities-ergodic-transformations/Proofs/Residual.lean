module

public import Proofs.Tests
public import Proofs.Carriers

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def WeakContinuous (F : X → Measure Torus) :=
  ∀ f : C(Torus, ℝ), Continuous fun x => ∫ t, f t ∂F x

lemma weak_map {F : X → Measure Torus} (h : WeakContinuous F)
    {g : Torus → Torus} (hg : Continuous g) :
    WeakContinuous (fun x => (F x).map g) := by
  intro f
  convert h (f.comp ⟨g, hg⟩) using 1
  funext x
  exact integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable

lemma open_test {F G : X → Measure Torus} (hF : WeakContinuous F)
    (hG : WeakContinuous G) (ε : ℝ) :
    IsOpen {x | passes (F x) (G x) ε} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨f, hf, he⟩
  let g : C(Torus, ℝ) := 1-f
  exact ⟨{y | (∫ t, g t ∂F y) + (∫ t, f t ∂G y) < ε}, fun _ h => ⟨f, hf, h⟩,
    isOpen_lt ((hF g).add (hG f)) continuous_const, he⟩

lemma generic_test [BaireSpace Y] {i : Y → X} (hi : Continuous i)
    {F G : X → Measure Torus} [∀ x, IsFiniteMeasure (F x)] [∀ x, IsFiniteMeasure (G x)]
    (hF : WeakContinuous F) (hG : WeakContinuous G)
    (ha : ∀ U : Set Y, IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ closure (i '' U), passes (F x) (G x) ε) :
    IsGδ {y | F (i y) ⟂ₘ G (i y)} ∧ Dense {y | F (i y) ⟂ₘ G (i y)} := by
  let V (n : ℕ) := {x | passes (F x) (G x) (1/(n+1 : ℝ))}
  have ho (n : ℕ) : IsOpen (V n) := open_test hF hG _
  have he : {y | F (i y) ⟂ₘ G (i y)} = ⋂ n, i ⁻¹' V n := by
    ext y
    simp only [Set.mem_ofPred, mem_iInter, mem_preimage, V]
    constructor
    · exact fun h n => passes_of_singular h (by positivity)
    · intro h
      apply singular_of_passes
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨f, hf, hh⟩ := h n
      exact ⟨f, hf, hh.trans hn⟩
  rw [he]
  have ho' (n : ℕ) : IsOpen (i ⁻¹' V n) := (ho n).preimage hi
  refine ⟨IsGδ.iInter (fun n => (ho' n).isGδ), dense_iInter_of_isOpen ho' ?_⟩
  intro n
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx, hp⟩ := ha U hU hne (1/(n+1 : ℝ)) (by positivity)
  obtain ⟨_, hV, y, hy, rfl⟩ := mem_closure_iff.mp hx (V n) (ho n) hp
  exact ⟨y, hy, hV⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [SecondCountableTopology P]
variable {u : P → Torus} {w : P → ℕ} {L : AddSubgroup Torus}

abbrev power (q : ℕ) (μ : Measure Torus) := μ.map (fun x => q • x)

lemma tiny_tail {μ : Measure Torus} [IsFiniteMeasure μ] {S : Set Torus}
    (hm : MeasurableSet S) {f g : Torus → Torus} (hf : Measurable f) (hg : Measurable g)
    (hs : (μ.restrict S).map f ⟂ₘ (μ.restrict S).map g) {ε : ℝ}
    (hμ : 2 * μ.real Sᶜ < ε) : passes (μ.map f) (μ.map g) ε := by
  have heq (k : Torus → Torus) (hk : Measurable k) :
      μ.map k = (μ.restrict S).map k + (μ.restrict Sᶜ).map k := by
    rw [← Measure.map_add _ _ hk, restrict_add_restrict_compl hm]
  rw [heq f hf, heq g hg]
  apply passes_perturbed hs
  have hm' (k : Torus → Torus) (hk : Measurable k) :
      ((μ.restrict Sᶜ).map k).real univ = μ.real Sᶜ := by
    simp only [Measure.real, Measure.map_apply hk MeasurableSet.univ,
      preimage_univ, restrict_apply_univ]
  rw [hm' f hf, hm' g hg, ← two_mul]
  exact hμ

lemma small_remainder (hc : Countable L) (hi : IndependentMod L u)
    (hu : Continuous u) (hw : Continuous w) (hp : ∀ t, 0 < w t)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    {μ : Measure Torus} [IsFiniteMeasure μ] {ε : ℝ}
    (hμ : 2 * μ.real (carrier L u w)ᶜ < ε) :
    passes (power q μ) (power r μ) ε := by
  let S := carrier L u w
  have hm : MeasurableSet S := measurable_sigmaCompact (carrier_sigmaCompact hc hu hw)
  have he : (μ.restrict S) Sᶜ = 0 := by rw [restrict_apply hm.compl]; simp
  exact tiny_tail hm (by fun_prop) (by fun_prop) (carrier_proof hc hi hu hw hp hq hr hne he he) hμ

end SpectralMultiplicity
