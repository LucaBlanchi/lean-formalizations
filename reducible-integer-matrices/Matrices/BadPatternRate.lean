module

public import Matrices.JointIrreducible
public import Matrices.BadFlagEncoding
public import Matrices.PatternOrder

@[expose] public section


open Real Filter Polynomial
namespace Matrices
noncomputable section

/-- Count a matrix only if all its coprime factorizations of these degrees
are squarefree and have the full product Galois action. -/
def goodPatternCount (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) : ℕ :=
  (family b T (fun A : Mat n => HasPattern k A.charpoly irr ∧
    ¬ HasBadPattern k A.charpoly)).card

theorem good_pattern_irreducible (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (hk : ∀ i, 0 < k i) (b : Body) (T : ℝ) :
    goodPatternCount n k b T false = goodPatternCount n k b T true := by
  unfold goodPatternCount
  congr 1
  ext A
  rw [mem_family, mem_family]
  constructor
  · rintro ⟨hb,hp,h⟩
    exact ⟨hb,irreducible_pattern_of_not_bad hk hp h,h⟩
  · rintro ⟨hb,⟨f,hf,hc,he⟩,h⟩
    exact ⟨hb,⟨f,fun i => ⟨(hf i).1,(hf i).2.1,by simp⟩,hc,he⟩,h⟩

theorem good_pattern_bounds (n : ℕ) {r : ℕ} (k : Fin r → ℕ)
    (b : Body) (T : ℝ) (irr : Bool) :
    goodPatternCount n k b T irr ≤ patternCount n k b T irr ∧
    patternCount n k b T irr ≤ goodPatternCount n k b T irr + badPatternCount n k b T := by
  classical
  constructor
  · apply Finset.card_le_card
    intro A hA
    obtain ⟨hb,h,_⟩ := mem_family.mp hA
    exact mem_family.mpr ⟨hb,h⟩
  · unfold patternCount goodPatternCount badPatternCount
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro A hA
    obtain ⟨hb,h⟩ := mem_family.mp hA
    by_cases hbad : HasBadPattern k A.charpoly
    · exact Finset.mem_union.mpr (Or.inr (mem_family.mpr ⟨hb,hbad⟩))
    · exact Finset.mem_union.mpr (Or.inl (mem_family.mpr ⟨hb,h,hbad⟩))

def BadPatternRate (n : ℕ) {r : ℕ} (k : Fin r → ℕ) (b : Body) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ T : ℝ in atTop,
    (badPatternCount n k b T : ℝ) ≤
      C * T^(n^2-crossDegree k) * (log T)^(r-1) * exp (-a*sqrt (log T))

theorem BadPatternRate.proportions (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) (irr : Bool)
    (hu : BadPatternRate n k b) :
    Tendsto (fun T => (badPatternCount n k b T : ℝ) / patternCount n k b T irr)
      atTop (nhds 0) ∧
    Tendsto (fun T => (goodPatternCount n k b T irr : ℝ) / patternCount n k b T irr)
      atTop (nhds 1) := by
  obtain ⟨C,a,hC,ha,hU⟩ := hu
  obtain ⟨D,hD,hL⟩ := pattern_lower n b hr k hk hs
  have hl : ∀ᶠ T : ℝ in atTop,
      0 < (patternCount n k b T irr : ℝ) ∧
      T^(n^2-crossDegree k) * (log T)^(r-1) ≤ D * (patternCount n k b T irr : ℝ) := by
    filter_upwards [hL,eventually_gt_atTop (1:ℝ)] with T ht hT
    have h : patternCount n k b T true ≤ patternCount n k b T irr := by
      cases irr
      · exact irreducible_pattern_le n k b T
      · exact le_rfl
    have h1 := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h) hD.le)
    have ht0 := zero_lt_one.trans hT
    have hlog := log_pos hT
    exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) hD.le,h1⟩
  have he : Tendsto (fun T : ℝ => C * D * exp (-a * sqrt (log T))) atTop (nhds 0) := by
    have ht : Tendsto (fun T : ℝ => exp (-a * sqrt (log T))) atTop (nhds 0) :=
      tendsto_exp_atBot.comp ((tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop_of_neg
        (neg_neg_of_pos ha))
    simpa using ht.const_mul (C*D)
  have hz : Tendsto (fun T => (badPatternCount n k b T : ℝ) / patternCount n k b T irr)
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ he
    filter_upwards [hl,hU] with T ht hu'
    apply (div_le_iff₀ ht.1).mpr
    refine hu'.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 hC.le) (exp_pos (-a * sqrt (log T))).le]
  refine ⟨hz,?_⟩
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub hz
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hl] with T hT
    have h1 : (patternCount n k b T irr : ℝ) ≤
        goodPatternCount n k b T irr + (badPatternCount n k b T : ℝ) := by
      exact_mod_cast (good_pattern_bounds n k b T irr).2
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hT.1, one_mul]
    exact h1
  · filter_upwards [hl] with T hT
    exact (div_le_one hT.1).mpr (Nat.cast_le.mpr (good_pattern_bounds n k b T irr).1)

end
end Matrices

