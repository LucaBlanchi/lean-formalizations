module

public import Proofs.Residual
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Baire.Lemmas

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical MeasureTheory Measure Set Filter Function
open scoped Topology Pointwise

variable {P : Type} {L : AddSubgroup Torus} {u : P → Torus} {w : P → ℕ}

def NoTorsion (L : AddSubgroup Torus) :=
  ∀ a ∈ L, ∀ n : ℕ, 0 < n → n • a = 0 → a = 0

lemma rational_avoidance (hi : IndependentMod L u) (ht : NoTorsion L)
    {a : Torus} (ha : a ∈ rationalShifts) {x y : Torus}
    (hx : x ∈ carrier L u w) (hy : y ∈ carrier L u w) : x ≠ a + y := by
  intro he
  obtain ⟨hne, t, ht', hz⟩ := ha
  have ha' : ∃ c : P →₀ ℤ, ∃ l ∈ L, a = l + evaluate u c := by
    simp only [carrier, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred] at hx hy
    obtain ⟨n, b, e, X, _, rfl⟩ := hx
    obtain ⟨k, d, f, Y, _, rfl⟩ := hy
    refine ⟨coefficients 1 w X e - coefficients 1 w Y f, b.val - d.val,
      L.sub_mem b.property d.property, ?_⟩
    rw [map_sub, evaluate_coeff, evaluate_coeff, one_smul, one_smul, ← add_sub_add_comm,
        he, add_sub_cancel_right]
  obtain ⟨c, l, hl, h⟩ := ha'
  rw [h, smul_add] at hz
  have hc : t • c = 0 := by
    apply hi
    rw [map_nsmul, eq_neg_of_add_eq_zero_right hz]
    exact L.neg_mem (L.nsmul_mem hl _)
  have hc' : c = 0 := by
    ext x
    have h0 : t • c x = 0 := congrArg (fun f : P →₀ ℤ => f x) hc
    exact (nsmul_eq_zero_iff_right ht'.ne').mp h0
  rw [hc', map_zero, add_zero] at h
  subst a
  rw [hc', map_zero, smul_zero, add_zero] at hz
  exact hne (ht _ hl _ ht' hz)

lemma translated {S : Set Torus} (hS : MeasurableSet S) (a : Torus)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ a + y) (μ : Measure Torus) :
    μ.restrict S ⟂ₘ (μ.restrict S).map (fun x => a + x) := by
  refine ⟨Sᶜ, hS.compl, by rw [restrict_apply hS.compl]; simp, ?_⟩
  rw [compl_compl, Measure.map_apply (by fun_prop) hS, Measure.restrict_apply (hS.preimage (f := fun x => a + x) (by fun_prop))]
  have he : (fun x => a+x) ⁻¹' S ∩ S = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => h _ hy.1 y hy.2 rfl
  rw [he, measure_empty]

lemma singular_haar {μ : Measure Torus}
    (hs : ∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a+x)) : μ ⟂ₘ addHaar := by
  obtain ⟨B, hm, hB, hi⟩ := common_carrier μ hs
  refine ⟨Bᶜ, hm.compl, hB, ?_⟩
  rw [compl_compl]
  by_contra hn
  have h := Measure.sub_mem_nhds_zero_of_addHaar_pos addHaar B hm (pos_of_ne_zero hn)
  have ht : Tendsto (fun n : ℕ => (↑(1 / (n : ℝ)) : Torus)) atTop (𝓝 0) := by
    have he := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [map_zero] at he
    exact he
  obtain ⟨n, hn', hmem⟩ := ((eventually_gt_atTop 1).and (ht.eventually h)).exists
  obtain ⟨x, hx, y, hy, he⟩ := Set.mem_sub.mp hmem
  have ho : addOrderOf (x-y) = n := by
    rw [he]
    exact AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (by omega)
  have hzero := addOrderOf_nsmul_eq_zero (x-y)
  rw [ho, smul_sub] at hzero
  have hxy : x = y := hi n (Int.ofNat_ne_zero.mpr (by omega)) hx hy
    (by simpa only [natCast_zsmul] using sub_eq_zero.mp hzero)
  rw [hxy, sub_self, addOrderOf_zero] at ho
  exact hn'.ne ho

end SpectralMultiplicity
