module
public import Proofs.Witness
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]


theorem orthogonal (l : LinearForms (F : Filter ℕ) m) (h : ProductLaw F m μ)
    (s : S ⊆ Finset.univ.erase i) {a : Space J X → ℝ} (e : Measurable[fieldOf X S] a)
    (b : ∀ᵐ x ∂μ, |a x| ≤ 1) (t : Integrable a μ)
    (z : ∀ D, MeasurableSet[lower (fieldOf X) S] D → ∫ x in D, a x ∂μ = 0)
    (B) (v : B ∈ checks X S) : ∫ x in B, a x ∂μ = 0 := by
  by_contra ne
  let c := |∫ x in B, a x ∂μ|/2
  have p : 0 < c := half_pos (abs_pos.mpr ne)
  obtain ⟨d,pd,w⟩ := witness l h s p
  obtain ⟨k,kp⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).eventually (gt_mem_nhds (lt_min p pd))).exists
  obtain ⟨g,u,f⟩ := dyadic k e b t
  have ig : Integrable g μ := u.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have diff (A : Set (Space J X)) :
      |(∫ x in A, a x ∂μ) - ∫ x in A, g x ∂μ| < min c d := by
    rw [← integral_sub t.integrableOn ig.integrableOn]
    exact abs_integral_le_integral_abs.trans_lt
      ((integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _)
        (t.sub ig).abs).trans_lt (f.trans_lt kp))
  have big : c < |∫ x in B, g x ∂μ| := by
    have e' := (diff B).trans_le (min_le_left _ _)
    have m' := abs_sub_abs_le_abs_sub (∫ x in B, a x ∂μ) (∫ x in B, g x ∂μ)
    unfold c at *
    linarith
  obtain ⟨D,sD,zD⟩ := w _ u B v big
  have q := (diff D).trans_le (min_le_right _ _)
  rw [z _ sD,zero_sub,abs_neg] at q
  exact q.not_ge zD

theorem independence (l : LinearForms (F : Filter ℕ) m) (h : ProductLaw F m μ)
    (s : S ⊆ Finset.univ.erase i) :
    Relative μ (fieldOf X S) (others (fieldOf X) S) (lower (fieldOf X) S) := by
  intro D hd
  let L := lower (fieldOf X) S
  let R := others (fieldOf X) S
  have hl : L ≤ fieldOf X S := lower_le (mono X)
  have hr : R ≤ borel (Space J X) := iSup_le fun T => iSup_le fun _ => bound X T
  have hlr : L ≤ R := by
    refine iSup_le fun T => iSup_le fun ht => le_iSup_of_le T (le_iSup_of_le ?_ le_rfl)
    exact ⟨(Finset.card_lt_card ht).le, ht.2⟩
  have hb := hl.trans (bound X S)
  have hd' := bound X S _ hd
  let g := μ[hit D | L]
  have hi := hit_int (μ := μ) hd'
  have hg : Integrable g μ := integrable_condExp
  have mg : StronglyMeasurable[L] g := stronglyMeasurable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hr hi (fun _ _ _ => hg.integrableOn) ?_
    (mg.mono hlr).aestronglyMeasurable
  intro A ha _
  refine induction_on_inter (C := fun A _ =>
    ∫ x in A, g x ∂μ = ∫ x in A, hit D x ∂μ)
    (check_eq X S) (check_pi _ _) (by simp) ?_ ?_ ?_ A ha
  · intro B b
    have me : Measurable[fieldOf X S] (g - hit D) :=
      (mg.mono hl).measurable.sub (measurable_const.indicator hd)
    have bdd : ∀ᵐ x ∂μ, |(g - hit D) x| ≤ 1 := by
      filter_upwards [ce_nonneg (μ := μ) L D,ce_le (μ := μ) hb hd'] with x hx hx'
      change 0 ≤ g x at hx
      change g x ≤ 1 at hx'
      change |g x - hit D x| ≤ 1
      have u : 0 ≤ hit D x := hit_nonneg D x
      have u' : hit D x ≤ 1 := hit_bound D x
      rw [abs_le]; constructor <;> linarith
    have zero (T) (ht : MeasurableSet[L] T) : ∫ x in T, (g - hit D) x ∂μ = 0 := by
      simp only [Pi.sub_apply,integral_sub hg.integrableOn hi.integrableOn]
      exact sub_eq_zero.mpr (setIntegral_condExp hb hi ht)
    have r := orthogonal l h s me bdd (hg.sub hi) zero B b
    simp only [Pi.sub_apply,integral_sub hg.integrableOn hi.integrableOn,sub_eq_zero] at r
    exact r
  · intro U hu ih
    rw [setIntegral_compl (hr _ hu) hg,setIntegral_compl (hr _ hu) hi,ih]
    simp only [g,integral_condExp hb]
  · intro f hd hm ih
    rw [integral_iUnion (fun i => hr _ (hm i)) hd hg.integrableOn,
      integral_iUnion (fun i => hr _ (hm i)) hd hi.integrableOn]
    exact tsum_congr ih
end SimplexRemoval.Stone
