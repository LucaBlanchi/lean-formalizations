module
public import Proofs.Integrals

@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
namespace SimplexRemoval
variable {Ω : Type*} {m R r F L : MeasurableSpace Ω}
variable {μ : Measure[m] Ω} [IsFiniteMeasure μ]

/-- Every event on the eliminated face has the same conditional
probability on all remaining faces as on its proper subfaces. -/
def Relative (μ : Measure[m] Ω) (F R L : MeasurableSpace Ω) : Prop :=
  ∀ D, MeasurableSet[F] D → μ[hit D | R] =ᵐ[μ] μ[hit D | L]

def rectangles (r F : MeasurableSpace Ω) : Set (Set Ω) :=
  {u | ∃ Y D, MeasurableSet[r] Y ∧ MeasurableSet[F] D ∧ u = Y ∩ D}

theorem rectangles_pi (r F : MeasurableSpace Ω) : IsPiSystem (rectangles r F) := by
  rintro _ ⟨Y,D,hY,hD,rfl⟩ _ ⟨Y',D',hY',hD',rfl⟩ _
  exact ⟨Y ∩ Y',D ∩ D',hY.inter hY',hD.inter hD',by ext; simp; tauto⟩

theorem rectangles_generate (r F : MeasurableSpace Ω) :
    r ⊔ F = generateFrom (rectangles r F) := by
  apply le_antisymm
  · apply sup_le
    · intro u hu
      exact measurableSet_generateFrom ⟨u,univ,hu,MeasurableSet.univ,(inter_univ u).symm⟩
    · intro u hu
      exact measurableSet_generateFrom ⟨univ,u,MeasurableSet.univ,hu,(univ_inter u).symm⟩
  · refine generateFrom_le ?_
    rintro _ ⟨Y,D,hY,hD,rfl⟩
    exact MeasurableSet.inter ((le_sup_left : r ≤ r ⊔ F) _ hY) ((le_sup_right : F ≤ r ⊔ F) _ hD)

theorem rectangle_eq (hR : R ≤ m) (hr : r ≤ R) (hL : L ≤ r) (hF : F ≤ m)
    (rel : Relative μ F R L) {Y D T : Set Ω}
    (hy : MeasurableSet[r] Y) (hd : MeasurableSet[F] D) (ht : MeasurableSet[R] T) :
    ∫ x in Y ∩ D, μ[hit T | r] x ∂μ = ∫ x in Y ∩ D, hit T x ∂μ := by
  have hr' := hr.trans hR
  have hL' := hL.trans hr'
  have hy' := hr _ hy
  have ht' := hR _ ht
  have hd' := hF _ hd
  have hce : StronglyMeasurable[R] (μ[hit T | r]) := stronglyMeasurable_condExp.mono hr
  have hci : Integrable (μ[hit T | r]) μ := integrable_condExp
  have hcp : StronglyMeasurable[r] (μ[hit D | L]) := stronglyMeasurable_condExp.mono hL
  rw [event_pull hR hy' hce hci hd',event_pull (g := hit T) hR hy'
    ((measurable_const.indicator ht).stronglyMeasurable) (hit_int ht') hd']
  have aux (g : Ω → ℝ) :
      ∫ x in Y, g x * μ[hit D | R] x ∂μ = ∫ x in Y, μ[hit D | L] x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := Y) (rel D hd)] with x hx
    rw [hx,mul_comm]
  rw [aux,aux,pull hr' hy hcp (hit_int ht') (ce_mul_int hL' hd' (hit_int ht'))]

theorem transfer (hR : R ≤ m) (hr : r ≤ R) (hL : L ≤ r) (hF : F ≤ m)
    (rel : Relative μ F R L) {T A : Set Ω}
    (ht : MeasurableSet[R] T) (ha : MeasurableSet[r ⊔ F] A) :
    ∫ x in A, μ[hit T | r] x ∂μ = ∫ x in A, hit T x ∂μ := by
  have hj : r ⊔ F ≤ m := sup_le (hr.trans hR) hF
  have hi := hit_int (μ := μ) (hR _ ht)
  have hc : Integrable (μ[hit T | r]) μ := integrable_condExp
  refine induction_on_inter (C := fun A _ =>
    ∫ x in A, μ[hit T | r] x ∂μ = ∫ x in A, hit T x ∂μ)
    (rectangles_generate r F) (rectangles_pi _ _) (by simp) ?_ ?_ ?_ A ha
  · rintro _ ⟨Y,D,hy,hd,rfl⟩
    exact rectangle_eq hR hr hL hF rel hy hd ht
  · intro U hu ih
    rw [setIntegral_compl (hj _ hu) hc,setIntegral_compl (hj _ hu) hi,
      integral_condExp (hr.trans hR),ih]
  · intro f hd hm ih
    rw [integral_iUnion (fun i => hj _ (hm i)) hd hc.integrableOn,
      integral_iUnion (fun i => hj _ (hm i)) hd hi.integrableOn]
    exact tsum_congr ih

end SimplexRemoval
