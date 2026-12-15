module

public import Matrices.PrescribedFiniteFibre
public import Matrices.LocalOrderGlobal

@[expose] public section

namespace Matrices.Prescribed
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable section

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  (μ : Measure G) [IsMulRightInvariant μ]

theorem finite_label {α : Type} [Fintype α] {K : Set G} (hK : MeasurableSet K)
    (hk : μ K = 1) (D : Set G) (l : D → α)
    (h : ∀ x : D, ∀ y : G, (∃ hy : y ∈ D,l ⟨y,hy⟩ = l x) ↔ y * x.val⁻¹ ∈ K) :
    MeasurableSet D ∧ μ D ≤ Fintype.card α := by
  classical
  let S (i : α) := {y : G | ∃ hy : y ∈ D,l ⟨y,hy⟩ = i}
  have hs (i : α) : MeasurableSet (S i) ∧ μ (S i) ≤ 1 := by
    by_cases hi : ∃ x : D,l x = i
    · obtain ⟨x,rfl⟩ := hi
      have he : S (l x) = (· * x.val⁻¹) ⁻¹' K := Set.ext (h x)
      rw [he,measure_preimage_mul_right,hk]
      exact ⟨hK.preimage (measurable_mul_const _),le_rfl⟩
    · have he : S i = ∅ := eq_empty_iff_forall_notMem.mpr fun y => by
        rintro ⟨hy,he⟩;exact hi ⟨⟨y,hy⟩,he⟩
      simp [he]
  have he : D = ⋃ i,S i := by
    ext x;rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨_,hx,_⟩ => hx⟩
  rw [he]
  refine ⟨MeasurableSet.iUnion (fun i => (hs i).1), (measure_iUnion_le _).trans ?_⟩
  rw [tsum_fintype]
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => (hs i).2

open LocalOrder
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  (ν : Measure H) [SFinite μ] [SFinite ν] [IsMulRightInvariant ν]
  {ρ : H →* G} (hρ : Measurable ρ)
  {a k n : ℕ} {O : Type} [CommRing O] [IsAddTorsionFree O]
  [Module.Free ℤ O] [Module.Finite ℤ O] (P : PowerOrder O k)

include hρ in
theorem finite_global_bound (hn : a*(k+1) ≤ n) {K : Set G} (hK : MeasurableSet K)
    (hk : μ K = 1) {U : Set H} (hU : MeasurableSet U) (hu : ν U = 1)
    (D : Set G) (l : D → P.globalSet a)
    (h : ∀ x : D, ∀ y : G, (∃ hy : y ∈ D,l ⟨y,hy⟩ = l x) ↔ y * x.val⁻¹ ∈ K)
    {s : G → Prop} (hc : ∀ x,s x → ∃ t : H,∀ u ∈ U,x * ρ (t * u⁻¹) ∈ D) :
    let m := P.R.toAddSubgroup.index
    Dominates μ ν (fun x h => x * ρ h) (· ∈ D) s
      ((m : ℝ≥0∞)^(a^2) * m.divisors.card^localExponent n) := by
  intro m f hf hs C hb
  obtain ⟨ht,hd⟩ := P.global_bound hn
  let : Fintype (P.globalSet a) := ht.fintype
  obtain ⟨hD,hM⟩ := finite_label μ hK hk D l h
  refine (finite_fibre μ ν hρ hD hU hu hc f hf hs C hb).trans
    (mul_le_mul_of_nonneg_right (hM.trans ?_) zero_le)
  rw [Set.fintypeCard_eq_ncard]
  unfold PowerOrder.globalCount at hd
  exact_mod_cast hd

end
end Matrices.Prescribed
