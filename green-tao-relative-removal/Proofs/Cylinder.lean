module
public import Proofs.Stone
public import Proofs.Faces
public import Mathlib.MeasureTheory.Measure.MeasuredSets
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]

def cys (X : ℕ → Type) (S : Finset J) : Set (Set (Space J X)) :=
  {D | IsClopen D ∧ ∀ (n : ℕ) (x y : J → X n), (∀ j ∈ S, x j = y j) →
    (point n x ∈ D ↔ point n y ∈ D)}

abbrev fieldOf (X : ℕ → Type) (S : Finset J) := generateFrom (cys X S)

section
omit [Fintype J] [DecidableEq J] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
theorem cy_univ : Set.univ ∈ cys X S := ⟨isClopen_univ,by simp⟩
theorem ring (X : ℕ → Type) (S : Finset J) : IsSetRing (cys X S) := by
  refine ⟨⟨isClopen_empty,by simp⟩,?_,?_⟩
  · intro s t a b
    exact ⟨a.1.union b.1,fun n x y h => or_congr (a.2 n x y h) (b.2 n x y h)⟩
  · intro s t a b
    exact ⟨a.1.inter b.1.compl,fun n x y h => and_congr (a.2 n x y h) (not_congr (b.2 n x y h))⟩

theorem mono (X : ℕ → Type) : Monotone (fieldOf (J:=J) X) := by
  intro s t h
  exact generateFrom_mono (fun _ q => ⟨q.1,fun n x y u => q.2 n x y fun j hj => u j (h hj)⟩)

theorem bound (X : ℕ → Type) (S : Finset J) : fieldOf X S ≤ borel (Space J X) :=
  generateFrom_le fun _ h => h.1.1.measurableSet

def cylinder (b : ∀ n, (J → X n) → ℝ) : Set (Space J X) :=
  {u | {z : Σ n, J → X n | b z.1 z.2 = 1} ∈ u}

theorem cy_point (b : ∀ n, (J → X n) → ℝ) (n) (x) :
    point n x ∈ cylinder b ↔ b n x = 1 := Ultrafilter.mem_pure

theorem cy_mem {b : ∀ n, (J → X n) → ℝ} (h : ∀ n, Away S (b n)) : cylinder b ∈ cys X S := by
  refine ⟨⟨?_,ultrafilter_isOpen_basic _⟩,?_⟩
  · rw [← isOpen_compl_iff]
    change IsOpen {u : Space J X | {z : Σ n, J → X n | b z.1 z.2 = 1} ∉ u}
    simpa only [Ultrafilter.compl_mem_iff_notMem] using
      ultrafilter_isOpen_basic {z : Σ n, J → X n | b z.1 z.2 = 1}ᶜ
  intro n x y e
  rw [cy_point,cy_point,h n x y e]

theorem cy_val {b : ∀ n, (J → X n) → ℝ} (h : ∀ n, Bit (b n)) (n x) :
    hit (cylinder b) (point n x) = b n x := by
  rcases h n x with t|t <;> simp [hit,cy_point,t]

theorem approx_set (γ : Measure (Space J X)) [IsFiniteMeasure γ] {D : Set (Space J X)}
    (d : MeasurableSet[fieldOf X S] D) {ε : ℝ} (p : 0 < ε) :
    ∃ B ∈ cys X S, γ.real (B ∆ D) < ε := by
  have b : fieldOf X S ≤ borel (Space J X) := bound X S
  obtain ⟨B,hB,e⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    _ (fieldOf X S) (γ.trim b) (by infer_instance) _ (ring X S)
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr cy_univ,by simp⟩
    rfl D d _ (ENNReal.ofReal_pos.mpr p)
  rw [trim_measurableSet_eq b ((measurableSet_generateFrom hB).symmDiff d)] at e
  exact ⟨B,hB,ENNReal.toReal_lt_of_lt_ofReal e⟩
end
end SimplexRemoval.Stone
