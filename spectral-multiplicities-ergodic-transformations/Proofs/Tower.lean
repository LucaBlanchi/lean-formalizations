module

public import Proofs.Translations

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Set Filter Function

/-- A compact alphabet of independent points modulo a countable torsion-free
group of rotations. Weighting accommodates the different lattice ranks. -/
def SignedCarrier (S : Set Torus) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : CompactSpace P)
    (_ : SecondCountableTopology P) (u : P → Torus) (w : P → ℕ) (L : AddSubgroup Torus),
    Countable L ∧ NoTorsion L ∧ IndependentMod L u ∧ Continuous u ∧ Continuous w ∧
    (∀ t, 0 < w t) ∧ S = carrier L u w

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Approximation (i : Y → X) (F : X → Measure Torus) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ x ∈ closure (i '' U), ∃ S : Set Torus, SignedCarrier S ∧ (F x).real Sᶜ < ε

section
variable [BaireSpace Y] {i : Y → X} {F : X → Measure Torus} [∀ x, IsFiniteMeasure (F x)]

lemma separated_translations (hi : Continuous i) (hF : WeakContinuous F)
    (ha : Approximation i F) {a : Torus} (ha' : a ∈ rationalShifts) :
    ∀ᶠ y in residual Y, F (i y) ⟂ₘ (F (i y)).map (fun x => a + x) := by
  apply (fun h => residual_of_dense_Gδ h.1 h.2)
    (generic_test hi hF (weak_map hF (g := fun x => a+x) (by fun_prop)) ?_)
  intro U hU hne ε hε
  obtain ⟨x, hx, S, ⟨P, _, _, _, _, u, w, L, hc, ht, hL, hu, hw, _, rfl⟩, hμ⟩ :=
    ha U hU hne _ (half_pos hε)
  have hm := measurable_sigmaCompact (carrier_sigmaCompact hc hu hw)
  have he := translated hm a (fun _ hx _ hy => rational_avoidance hL ht ha' hx hy) (F x)
  refine ⟨x, hx, ?_⟩
  have hh : 2 * (F x).real (carrier L u w)ᶜ < ε := by linarith
  have hh' := tiny_tail hm (μ := F x) measurable_id
    (show Measurable (fun x => a + x) by fun_prop) (by rw [Measure.map_id]; exact he) hh
  rwa [Measure.map_id] at hh'

lemma separated_powers (hi : Continuous i) (hF : WeakContinuous F) (ha : Approximation i F)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) :
    ∀ᶠ y in residual Y, power q (F (i y)) ⟂ₘ power r (F (i y)) := by
  apply (fun h => residual_of_dense_Gδ h.1 h.2)
    (generic_test hi (F := fun x => power q (F x)) (G := fun x => power r (F x))
      (weak_map hF (by fun_prop)) (weak_map hF (by fun_prop)) ?_)
  intro U hU hne' ε hε
  obtain ⟨x, hx, S, ⟨P, _, _, _, _, u, w, L, hc, _, hL, hu, hw, hp, rfl⟩, hμ⟩ :=
    ha U hU hne' _ (half_pos hε)
  exact ⟨x, hx, small_remainder hc hL hu hw hp hq hr hne (by linarith)⟩
end

lemma sum_separation (F : ℕ → Measure Torus) (hn : ∀ n k, n ≤ k → F n ≪ F k)
    {f g : Torus → Torus} (hf : Measurable f) (hg : Measurable g)
    (hs : ∀ n, (F n).map f ⟂ₘ (F n).map g) :
    (Measure.sum F).map f ⟂ₘ (Measure.sum F).map g := by
  rw [Measure.map_sum hf.aemeasurable, Measure.map_sum hg.aemeasurable,
    MutuallySingular.sum_left]
  intro n
  rw [MutuallySingular.sum_right]
  intro k
  exact (hs (max n k)).mono_ac ((hn n _ (le_max_left _ _)).map hf)
    ((hn k _ (le_max_right _ _)).map hg)

def Separated (μ : Measure Torus) : Prop :=
  (μ ⟂ₘ addHaar) ∧ (∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a+x)) ∧
  ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r → power q μ ⟂ₘ power r μ

lemma sum_result (F : ℕ → Measure Torus) (hn : ∀ n k, n ≤ k → F n ≪ F k)
    (ht : ∀ n, ∀ a ∈ rationalShifts, F n ⟂ₘ (F n).map (fun x => a+x))
    (hs : ∀ n, ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r → power q (F n) ⟂ₘ power r (F n)) :
    Separated (Measure.sum F) := by
  have hall (a) (ha : a ∈ rationalShifts) :
      Measure.sum F ⟂ₘ (Measure.sum F).map (fun x => a+x) := by
    have hh := sum_separation F hn measurable_id (show Measurable (fun x => a+x) by fun_prop)
      (fun n => by rw [Measure.map_id]; exact ht n a ha)
    rwa [Measure.map_id] at hh
  exact ⟨singular_haar hall, hall, fun q r hq hr hne => sum_separation F hn
    (by fun_prop) (by fun_prop) (fun n => hs n q r hq hr hne)⟩

/-- From finite-stage approximations in a weak topology to simultaneous
separation on a residual subset of the stronger Baire topology. F n has
already absorbed the positive weight of the nth stage. -/
theorem tower_proof [BaireSpace Y] {i : Y → X} (hi : Continuous i)
    {F : ℕ → X → Measure Torus} [∀ n x, IsFiniteMeasure (F n x)]
    (hF : ∀ n, WeakContinuous (F n)) (ha : ∀ n, Approximation i (F n))
    (hn : ∀ y n k, n ≤ k → F n (i y) ≪ F k (i y)) :
    ∀ᶠ y in residual Y, Separated (Measure.sum fun n => F n (i y)) := by
  let _ := shifts_countable.to_subtype
  have ht : ∀ᶠ y in residual Y, ∀ n, ∀ a : rationalShifts,
      F n (i y) ⟂ₘ (F n (i y)).map (fun x => a.val+x) :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun a =>
      separated_translations hi (hF n) (ha n) a.property
  have hs : ∀ᶠ y in residual Y, ∀ n, ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r →
      power q (F n (i y)) ⟂ₘ power r (F n (i y)) :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun q =>
      eventually_countable_forall.mpr fun r => eventually_countable_forall.mpr fun hq =>
        eventually_countable_forall.mpr fun hr => eventually_countable_forall.mpr fun hne =>
          separated_powers hi (hF n) (ha n) hq hr hne
  filter_upwards [ht, hs] with y hy hy'
  exact sum_result _ (hn y) (fun n a h => hy n ⟨a, h⟩) hy'

end SpectralMultiplicity
