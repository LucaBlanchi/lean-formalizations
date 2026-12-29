module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Analysis.Fourier.AddCircle

/- The conull change of spectral parameter under powers, including the
claim for every dominated factor type and every multiplicity function. -/
@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Function

abbrev Torus := AddCircle (1 : ℝ)

/-- Rational translations other than the identity. -/
def rationalShifts : Set Torus := {a | a ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ k • a = 0}

lemma shifts_countable : rationalShifts.Countable := by
  have hc : (⋃ k : ℕ, {a : Torus | (k+1) • a = 0}).Countable :=
    Set.countable_iUnion fun k => (AddCircle.finite_torsion (1 : ℝ) (Nat.succ_pos k)).countable
  apply hc.mono
  rintro a ⟨_, k, hk, ha⟩
  cases k with
  | zero => contradiction
  | succ k => exact Set.mem_iUnion.mpr ⟨k, ha⟩

lemma common_carrier (μ : Measure Torus)
    (ht : ∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a + x)) :
    ∃ B : Set Torus, MeasurableSet B ∧ μ Bᶜ = 0 ∧
      ∀ q : ℤ, q ≠ 0 → B.InjOn (fun x => q • x) := by
  let _ := shifts_countable.to_subtype
  let S (i : rationalShifts) := (ht i.val i.property).nullSet
  have hS (i : rationalShifts) : MeasurableSet (S i) :=
    (ht i.val i.property).measurableSet_nullSet
  have hT (i : rationalShifts) : μ {x | i.val + x ∉ S i} = 0 := by
    have h := (ht i.val i.property).measure_compl_nullSet
    rw [Measure.map_apply (by fun_prop) (hS i).compl] at h
    exact h
  let B := ⋂ i : rationalShifts, (S i)ᶜ ∩ ((fun x => i.val + x) ⁻¹' S i)
  have hB : MeasurableSet B :=
    MeasurableSet.iInter fun i => (hS i).compl.inter ((hS i).preimage (by fun_prop))
  have hfull : ∀ᵐ x ∂μ, x ∈ B := by
    simp only [B, Set.mem_iInter, ae_all_iff]
    intro i
    exact Filter.Eventually.and
      (show ∀ᵐ x ∂μ, x ∉ S i from ae_iff.mpr (by
        simp [S]))
      (show ∀ᵐ x ∂μ, i.val + x ∈ S i from ae_iff.mpr (hT i))
  refine ⟨B, hB, ae_iff.mp hfull, ?_⟩
  intro q hq x hx y hy he
  by_contra hn
  have hz : q • (x-y) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr he
  let a : rationalShifts := ⟨x-y, sub_ne_zero.mpr hn, q.natAbs, Int.natAbs_pos.mpr hq,
    natAbs_nsmul_eq_zero.mpr hz⟩
  have hs : a.val + y ∈ S a := (Set.mem_iInter.mp hy a).2
  rw [show a.val + y = x from sub_add_cancel _ _] at hs
  exact (Set.mem_iInter.mp hx a).1 hs

theorem powers_proof (μ : Measure Torus)
    (ht : ∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a + x)) :
    ∃ B : Set Torus, MeasurableSet B ∧ μ Bᶜ = 0 ∧
    ∀ q : ℤ, q ≠ 0 → ∃ g : Torus → Torus, Measurable g ∧
      Set.LeftInvOn g (fun x => q • x) B ∧
      ∀ ν : Measure Torus, ν ≪ μ → ∀ f : Torus → ℕ∞, Measurable f →
        (ν.map (fun x => q • x)).map (f ∘ g) = ν.map f := by
  obtain ⟨B, hB, hfull, hinj⟩ := common_carrier μ ht
  let _ := hB.standardBorel
  refine ⟨B, hB, hfull, ?_⟩
  intro q hq
  let u := fun x : B => q • x.val
  have he : MeasurableEmbedding u :=
    (show Measurable u by unfold u; fun_prop).measurableEmbedding
      (fun x y h => Subtype.ext (hinj q hq x.property y.property h))
  obtain ⟨g, hg, hinv⟩ := he.exists_measurable_extend
    (measurable_subtype_coe (p := fun x => x ∈ B)) (fun _ => inferInstance)
  have hi : Set.LeftInvOn g (fun x => q • x) B := fun x hx => congrFun hinv ⟨x,hx⟩
  refine ⟨g, hg, hi, ?_⟩
  intro ν hν f hf
  rw [Measure.map_map (hf.comp hg) (by fun_prop)]
  apply Measure.map_congr
  have hb : ∀ᵐ x ∂ν, x ∈ B := ae_iff.mpr (hν hfull)
  exact hb.mono fun x hx => congrArg f (hi hx)

end SpectralMultiplicity
