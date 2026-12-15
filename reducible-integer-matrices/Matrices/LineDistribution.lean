module

public import Matrices.LineCDFTransfer

@[expose] public section


namespace Matrices
open Matrix Module Submodule Finset Real Filter
open scoped Topology
noncomputable section

variable {n : ℕ}

def RationalEigenline (A : Mat n) (W : RatSpace n) : Prop :=
  finrank ℚ W = 1 ∧ W.map A.toLin' ≤ W

def ShortUniqueLine (A : Mat n) (T x : ℝ) : Prop :=
  (∃! W, RationalEigenline A W) ∧
  ∃ W, RationalEigenline A W ∧ log (rationalHeight W) / log T ≤ x

def uniqueLineCount (n : ℕ) (b : Body) (T : ℝ) :=
  (family b T (fun A : Mat n => ¬Irreducible A.charpoly ∧ ∃! W, RationalEigenline A W)).card

def shortUniqueCount (n : ℕ) (b : Body) (T x : ℝ) :=
  (family b T (fun A : Mat n => ¬Irreducible A.charpoly ∧ ShortUniqueLine A T x)).card

theorem shortUniqueCount_mono (n : ℕ) (b : Body) (T : ℝ) : Monotone (shortUniqueCount n b T) := by
  intro x y h
  apply card_le_card
  intro A ha
  obtain ⟨ha,hr,hu,W,hw,hx⟩ := mem_family.mp ha
  exact mem_family.mpr ⟨ha,hr,hu,W,hw,hx.trans h⟩

theorem shortUniqueCount_le (n : ℕ) (b : Body) (T x : ℝ) :
    shortUniqueCount n b T x ≤ uniqueLineCount n b T ∧
      uniqueLineCount n b T ≤ reducibleCount n b T := by
  constructor
  · apply card_le_card
    intro A ha
    obtain ⟨ha,hr,hu,_⟩ := mem_family.mp ha
    exact mem_family.mpr ⟨ha,hr,hu⟩
  · apply card_le_card
    intro A ha
    obtain ⟨ha,hr,_⟩ := mem_family.mp ha
    exact mem_family.mpr ⟨ha,hr⟩

private theorem RationalEigenline.eigen {A : Mat n} {W : RatSpace n} {T : ℝ} {b : Body}
    (h : RationalEigenline A W) (ha : InRegion b T A) :
    ∃ k : ℤ,A.charpoly.IsRoot (k:ℚ) := by
  have hn : W ≠ ⊥ := by
    intro hh
    have := h.1
    rw [hh,finrank_bot] at this
    contradiction
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨v,hv,he⟩ := primitive_line_of_ratVec hx'
  have hw : integerLine v = W := by
    rw [he]
    exact Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.singleton_subset_iff.mpr hx))
      (by rw [h.1,finrank_span_singleton hx'])
  exact linePres.eigen ha hv (by rw [linePres,hw]; exact h.2)

private theorem shortUnique_iff (hn : 3 ≤ n) {A : Mat n} {T : ℝ} (ht : 1 < T)
    {v : Fin n → ℤ} (hv : PrimitiveVector v) (ha : linePres v A) (x : ℝ) :
    (ShortUniqueLine A T x → ‖euclideanIntVector v‖ ≤ T^x) ∧
      (FullLineGalois n A.charpoly → ‖euclideanIntVector v‖ ≤ T^x → ShortUniqueLine A T x) := by
  have hl : RationalEigenline A (integerLine v) := ⟨finrank_span_singleton
    (fun h => hv.ne_zero (castRatVec_injective (h.trans (map_zero _).symm))),ha⟩
  have he : log (rationalHeight (integerLine v)) / log T ≤ x ↔ ‖euclideanIntVector v‖ ≤ T^x := by
    rw [hv.line_height,div_le_iff₀ (log_pos ht),← log_le_log_iff (norm_pos_iff.mpr (intVector_ne hv.ne_zero))
      (rpow_pos_of_pos (zero_lt_one.trans ht) x), log_rpow (zero_lt_one.trans ht)]
  constructor
  · rintro ⟨h,W,hw,hx⟩
    rw [h.unique hw hl] at hx
    exact he.mp hx
  · exact fun hg hx => ⟨hg.unique_line hn,integerLine v,hl,he.mpr hx⟩

def truncatedIncidences (n : ℕ) (b : Body) (T x : ℝ) : ℕ :=
  ∑ v ∈ lineCutoffVectors n T, if ‖euclideanIntVector v‖ ≤ T^x then
    (lineFamily b T v (fun _ => True)).card else 0

theorem truncated_sandwich (hn : 3 ≤ n) (b : Body) {T : ℝ} (ht : 1 < T) (x : ℝ) :
    let F := shortUniqueCount n b T x
    let I := truncatedIncidences n b T x
    let B := ∑ v ∈ lineCutoffVectors n T,(badLineFamily b T v).card
    2 * F ≤ I ∧ I ≤ 2 * F + B := by
  classical
  let P := fun A : Mat n => ShortUniqueLine A T x
  let G := fun A : Mat n => P A ∧ FullLineGalois n A.charpoly
  have he : shortUniqueCount n b T x = ((eigenFamily n b T).filter P).card := by
    unfold shortUniqueCount
    congr 1
    ext A
    rw [mem_family,mem_filter]
    constructor
    · rintro ⟨ha,_,hp⟩
      obtain ⟨W,hw,_⟩ := hp.2
      exact ⟨mem_family.mpr ⟨ha,hw.eigen ha⟩,hp⟩
    · rintro ⟨ha,hp⟩
      exact ⟨(mem_family.mp ha).1,(mem_family.mp (eigenFamily_subset_reducible (by omega) b T ha)).2,hp⟩
  have h2 : 2 * shortUniqueCount n b T x = ∑ A ∈ eigenFamily n b T,if P A then 2 else 0 := by
    rw [he,← Finset.sum_filter]
    simp [mul_comm]
  dsimp only
  constructor
  · refine le_trans (b := ∑ v ∈ lineCutoffVectors n T,(lineFamily b T v P).card) ?_ ?_
    · rw [h2,lineFamily_sum]
      apply sum_le_sum
      intro A ha
      by_cases hp : P A
      · simpa only [hp,ite_true] using (lineFiber_card hn ht.le ha).1
      · simp [hp]
    · apply sum_le_sum
      intro v hv
      have hp := (mem_lineCutoffVectors.mp hv).1
      split
      · apply card_le_card
        intro A ha
        obtain ⟨ha,hv,_⟩ := mem_family.mp ha
        exact mem_family.mpr ⟨ha,hv,trivial⟩
      · rename_i h
        apply le_of_eq
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨_,hv,hu⟩ := mem_family.mp ha
        exact h ((shortUnique_iff hn ht hp hv x).1 hu)
  · refine le_trans (b := (∑ v ∈ lineCutoffVectors n T,(lineFamily b T v G).card) +
        ∑ v ∈ lineCutoffVectors n T,(badLineFamily b T v).card) ?_ (Nat.add_le_add_right ?_ _)
    · rw [← sum_add_distrib]
      apply sum_le_sum
      intro v hv
      have hp := (mem_lineCutoffVectors.mp hv).1
      split
      · rename_i h
        refine le_trans (b := ((lineFamily b T v G) ∪ badLineFamily b T v).card)
          (card_le_card ?_) (card_union_le _ _)
        intro A ha
        obtain ⟨ha,hv,_⟩ := mem_family.mp ha
        by_cases hg : FullLineGalois n A.charpoly
        · exact mem_union.mpr (.inl (mem_family.mpr ⟨ha,hv,(shortUnique_iff hn ht hp hv x).2 hg h,hg⟩))
        · exact mem_union.mpr (.inr (mem_family.mpr ⟨ha,hv,hg⟩))
      · exact Nat.zero_le _
    · rw [lineFamily_sum,h2]
      apply sum_le_sum
      intro A ha
      by_cases hg : G A
      · simp only [hg,hg.1,ite_true,(lineFiber_card hn ht.le ha).2 hg.2,le_refl]
      · simp [hg]

end
end Matrices

namespace Matrices
open Matrix Module Submodule Finset Real Filter
open scoped Topology
noncomputable section

theorem shortUniqueCount_error {n : ℕ} (hn : 3 ≤ n) (b : Body)
    {x : ℝ} (hx : x ≤ (n:ℝ)-1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      |2 * (shortUniqueCount n b T x : ℝ) - T^(n^2-n+1) * harmonicLines n b (T^x)| ≤
        C*T^(n^2-n+1) := by
  obtain ⟨A,hA,hbad⟩ := bad_line_total hn
  obtain ⟨B,hB,hmain⟩ := line_main_total hn
  refine ⟨A+B,add_nonneg hA hB,fun {T} ht => ?_⟩
  have ht' : 1 < T := by linarith
  have hc : T^x ≤ lineCutoff n T := by
    calc
      _ ≤ T^((n:ℝ)-1) := rpow_le_rpow_of_exponent_le ht'.le hx
      _ = T^(n-1) := by rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ n by omega),rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by linarith)
        (le_mul_of_one_le_left (by linarith) (one_le_shortEigenConstant (by omega))) _
  have he : |2 * (shortUniqueCount n b T x : ℝ) - (truncatedIncidences n b T x : ℝ)| ≤
      lineBadTotal n b T := by
    obtain ⟨hl,hu⟩ := truncated_sandwich hn b ht' x
    have hl' : 2 * (shortUniqueCount n b T x : ℝ) ≤ truncatedIncidences n b T x := by exact_mod_cast hl
    have hu' : (truncatedIncidences n b T x : ℝ) ≤ 2 * (shortUniqueCount n b T x : ℝ) +
        lineBadTotal n b T := by unfold lineBadTotal; exact_mod_cast hu
    rw [abs_of_nonpos (sub_nonpos.mpr hl')]
    linarith
  rw [add_mul]
  refine (abs_sub_le _ (truncatedIncidences n b T x : ℝ) _).trans
    (add_le_add (he.trans (hbad ht'.le b)) ?_)
  let V := primitiveVectors n (T^x)
  have hv : ∀ v ∈ V,PrimitiveVector v := fun _ h => (mem_primitiveVectors.mp h).1
  have hV : ∀ v ∈ V,‖euclideanIntVector v‖ ≤ lineCutoff n T :=
    fun _ h => (mem_primitiveVectors.mp h).2.trans hc
  refine le_trans ?_ (hmain ht'.le V hv hV b)
  have hf : (lineCutoffVectors n T).filter (fun v => ‖euclideanIntVector v‖ ≤ T^x) =
      V.filter (fun v => orthogonalLastMinimum v ≤ shortEigenConstant n*T) := by
    ext v
    rw [mem_filter,mem_lineCutoffVectors,mem_filter,mem_primitiveVectors]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩,fun h => ⟨⟨h.1.1,h.2,h.1.2.trans hc⟩,h.1.2⟩⟩
  rw [truncatedIncidences,← Finset.sum_filter,hf,Nat.cast_sum,Finset.sum_filter,
    harmonicLines,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Subdistribution on the whole reducible family: matrices without a unique
rational eigenline contribute nothing to the numerator. -/
theorem line_height_distribution {n : ℕ} (hn : 3 ≤ n) (b : Body) (x : ℝ) :
    Tendsto (fun T => (shortUniqueCount n b T x : ℝ) / (reducibleCount n b T : ℝ))
      atTop (𝓝 (min 1 (max 0 (x/((n:ℝ)-1))))) :=
  line_cdf_transfer hn b (fun T y => (shortUniqueCount n b T y : ℝ))
    (fun T _ _ h => Nat.cast_le.mpr (shortUniqueCount_mono n b T h))
    (fun T y => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr
      ((shortUniqueCount_le n b T y).1.trans (shortUniqueCount_le n b T y).2)⟩)
    (fun _ _ h => shortUniqueCount_error hn b h) x

theorem unique_eigenline_proportion {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    Tendsto (fun T => (uniqueLineCount n b T : ℝ) / (reducibleCount n b T : ℝ))
      atTop (𝓝 1) := by
  have h := line_height_distribution hn b ((n:ℝ)-1)
  have hl : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [div_self hl.ne',max_eq_right zero_le_one,min_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun T => div_le_div_of_nonneg_right (Nat.cast_le.mpr (shortUniqueCount_le n b T _).1)
      (Nat.cast_nonneg _))
    (fun T => div_le_one_of_le₀ (Nat.cast_le.mpr (shortUniqueCount_le n b T 0).2) (Nat.cast_nonneg _))

/-- The same law, conditioning on existence of a unique rational eigenline. -/
theorem conditional_line_height_distribution {n : ℕ} (hn : 3 ≤ n) (b : Body) (x : ℝ) :
    Tendsto (fun T => (shortUniqueCount n b T x : ℝ) / (uniqueLineCount n b T : ℝ))
      atTop (𝓝 (min 1 (max 0 (x/((n:ℝ)-1))))) := by
  have hu := unique_eigenline_proportion hn b
  have h := (line_height_distribution hn b x).div hu one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds zero_lt_one)] with T ht
  have hp : (reducibleCount n b T : ℝ) ≠ 0 := by
    intro he
    change (0:ℝ) < _ / (reducibleCount n b T : ℝ) at ht
    rw [he,div_zero] at ht
    exact (lt_irrefl _ ht)
  exact div_div_div_cancel_right₀ hp _ _

end
end Matrices
