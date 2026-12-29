module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.AE

@[expose] public section

namespace JSJLocal

open MeasureTheory Set Filter
open scoped ENNReal

variable {R I P V Y : Type*} [CommRing R] {N : RingSeminorm R}

theorem integer_norm (h : IsNonarchimedean N) (hn : N 1 = 1) (z : ℤ) :
    N (z : R) ≤ 1 :=
  h.apply_intCast_le_one (by simp [hn]) hn (fun a => by simp)

theorem large_term (h : IsNonarchimedean N) (hn : N 1 = 1)
    (a : I → R) (s : Finset I) (D : I → ℤ)
    (hdeg : ∑ i ∈ s, a i * (D i : R) = 1) :
    ∃ i ∈ s, 1 ≤ N (a i) ∧ D i ≠ 0 := by
  have H : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hdeg
    have := congrArg N hdeg
    simp [hn] at this
  obtain ⟨i, hi, hmax⟩ := h.finset_image_add_of_nonempty (fun i => a i * (D i : R)) H
  rw [hdeg, hn] at hmax
  refine ⟨i, hi, ?_, ?_⟩
  · exact hmax.trans ((map_mul_le_mul _ _ _).trans
      (mul_le_of_le_one_right (apply_nonneg N _) (integer_norm h hn _)))
  · intro hd
    simp [hd] at hmax
    exact (not_le.mpr zero_lt_one) hmax

variable [AddCommGroup V] [Module ℝ V]

/-- At every cut, tetrahedron vertices on one side project to a single
point on the other. The points on the cut may be assigned to either side. -/
def Cut (x : P → Fin 4 → V) : Prop :=
  ∀ v w, v ≠ w → ∃ q r, ∀ j, x v j = q ∨ x w j = r

theorem single_piece {x : P → Fin 4 → V} (hx : Cut x) :
    Set.Subsingleton {v | AffineIndependent ℝ (x v)} := by
  intro v hv w hw
  change AffineIndependent ℝ (x v) at hv
  change AffineIndependent ℝ (x w) at hw
  by_contra hne
  obtain ⟨q, r, h⟩ := hx v w hne
  have h1 : ∀ i j, x v i = q → x v j = q → i = j :=
    fun i j hi hj => hv.injective (hi.trans hj.symm)
  have h2 : ∀ i j, x w i = r → x w j = r → i = j :=
    fun i j hi hj => hw.injective (hi.trans hj.symm)
  rcases h 0 with i|i <;> rcases h 1 with j|j <;> rcases h 2 with k|k <;>
    first | exact (by decide : (0 : Fin 4) ≠ 1) (h1 _ _ i j)
          | exact (by decide : (0 : Fin 4) ≠ 2) (h1 _ _ i k)
          | exact (by decide : (1 : Fin 4) ≠ 2) (h1 _ _ j k)
          | exact (by decide : (0 : Fin 4) ≠ 1) (h2 _ _ i j)
          | exact (by decide : (0 : Fin 4) ≠ 2) (h2 _ _ i k)
          | exact (by decide : (1 : Fin 4) ≠ 2) (h2 _ _ j k)

variable [MeasurableSpace Y] {μ : Measure Y}

theorem hull_bound {x : P → Fin 4 → V} (hx : Cut x)
    (s : Finset P) (U : P → Set Y) (v₃ : ℝ≥0∞)
    (hu : ∀ v ∈ s, μ (U v) ≤ v₃)
    (hn : ∀ v ∈ s, ¬ AffineIndependent ℝ (x v) → μ (U v) = 0) :
    μ (⋃ v ∈ s, U v) ≤ v₃ := by
  refine (measure_biUnion_finset_le s U).trans ?_
  by_cases h : ∃ v ∈ s, AffineIndependent ℝ (x v)
  · obtain ⟨v, hv, ha⟩ := h
    rw [Finset.sum_eq_single_of_mem v hv (fun w hw hne =>
      hn w hw (fun aw => hne (single_piece hx aw ha)))]
    exact hu _ hv
  · rw [Finset.sum_eq_zero (fun v hv => hn v hv (fun ha => h ⟨_, hv, ha⟩))]
    exact bot_le

/-- Local straightening data for one cycle. The measure space is the
disjoint union of the complete interiors of the hyperbolic pieces. P indexes
lifts, with only finitely many relevant lifts for each simplex. -/
structure Straight (μ : Measure Y) (v₃ : ℝ) (s : Finset I) (a : I → R)
    (x : I → P → Fin 4 → V) (pieces : I → Finset P)
    (U : I → P → Set Y) (D : I → P → Y → ℤ) : Prop where
  cut : ∀ i ∈ s, Cut (x i)
  volume : ∀ i ∈ s, ∀ v ∈ pieces i, μ (U i v) ≤ ENNReal.ofReal v₃
  degenerate : ∀ i ∈ s, ∀ v ∈ pieces i,
    ¬ AffineIndependent ℝ (x i v) → μ (U i v) = 0
  missed : ∀ i ∈ s, ∀ v ∈ pieces i, ∀ y, y ∉ U i v → D i v y = 0
  degree : ∀ᵐ y ∂μ, ∑ i ∈ s, a i * ∑ v ∈ pieces i, (D i v y : R) = 1

variable {v₃ : ℝ} {s : Finset I} {a : I → R}
    {x : I → P → Fin 4 → V} {pieces : I → Finset P}
    {U : I → P → Set Y} {D : I → P → Y → ℤ}

theorem count (h : IsNonarchimedean N) (hn : N 1 = 1)
    (st : Straight μ v₃ s a x pieces U D) :
    μ univ ≤ ENNReal.ofReal v₃ * ↑(s.filter (fun i => 1 ≤ N (a i))).card := by
  let S := s.filter (fun i => 1 ≤ N (a i))
  let C := fun i => ⋃ v ∈ pieces i, U i v
  have ha : (univ : Set Y) ≤ᵐ[μ] ⋃ i ∈ S, C i := by
    filter_upwards [st.degree] with y hy
    intro _
    have hd : ∑ i ∈ s, a i * ((∑ v ∈ pieces i, D i v y : ℤ) : R) = 1 := by
      simpa only [Int.cast_sum] using hy
    obtain ⟨i, hi, hlarge, hne⟩ :=
      large_term h hn a s (fun i => ∑ v ∈ pieces i, D i v y) hd
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hlarge⟩, ?_⟩
    by_contra hmiss
    exact hne (Finset.sum_eq_zero (fun v hv =>
      st.missed i hi v hv y (fun h => hmiss (mem_iUnion₂.mpr ⟨v, hv, h⟩))))
  refine (measure_mono_ae ha).trans ((measure_biUnion_finset_le S C).trans ?_)
  calc
    _ ≤ ∑ _i ∈ S, ENNReal.ofReal v₃ := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := (Finset.mem_filter.mp hi).1
      exact hull_bound (st.cut i hm) _ _ _ (st.volume i hm) (st.degenerate i hm)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem mass (h : IsNonarchimedean N) (hn : N 1 = 1)
    (st : Straight μ v₃ s a x pieces U D) (hv : 0 ≤ v₃) :
    μ univ ≤ ENNReal.ofReal (v₃ * ∑ i ∈ s, N (a i)) := by
  rw [ENNReal.ofReal_mul hv]
  refine (count h hn st).trans (mul_le_mul_right ?_ _)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  let S := s.filter (fun i => 1 ≤ N (a i))
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := by simp [S]
    _ ≤ ∑ i ∈ S, N (a i) := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => apply_nonneg _ _)

end JSJLocal
