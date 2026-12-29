module
public import Proofs.Domination
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Topology MeasureTheory MeasurableSpace Set Box
open scoped BigOperators ENNReal
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Ultrafilter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {S : Finset J}
open scoped symmDiff
variable {μ ν : Measure (Space J X)} [IsProbabilityMeasure μ]


structure Supported {Y : Type} [Fintype Y] (m A : Family J Y) (q : (J → Y) → ℝ) (M : ℝ) : Prop where
  faces : ∀ i, Face i (A i)
  bit : ∀ i, Bit (A i)
  nn : ∀ x, 0 ≤ q x
  prob : (𝔼 x, q x) = 1
  support : ∀ x, q x ≠ 0 → ∀ i, A i x = 1
  dom : ∀ i, ∀ g : (J → Y) → ℝ, Face i g → (∀ x, 0 ≤ g x) →
    (𝔼 x, q x * g x) ≤ M * 𝔼 x, m i x * g x

def simplex {Y : Type} [Fintype Y] (m A : Family J Y) :=
  observe m (fun x => ∏ i, A i x)

theorem face_away {Y : Type} {a : (J → Y) → ℝ} (t : Face i a) :
    Away (Finset.univ.erase i) a := by
  intro x y e
  have he : Function.update x i (y i) = y := by
    funext j
    by_cases h : j = i
    · simp [h]
    rw [Function.update_of_ne h]
    exact e j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  exact (t x (y i)).symm.trans (congrArg a he)

theorem limit_pos (l : LinearForms (F : Filter ℕ) m)
    {A : ∀ n, Family J (X n)} {q : ∀ n, (J → X n) → ℝ} {M : ℝ} (p : 0 ≤ M)
    (a : ∀ n, Supported (m n) (A n) (q n) M) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => simplex (m n) (A n)) (F : Filter ℕ) (𝓝 r) := by
  obtain ⟨μ,hμ,t⟩ := law F (fun n x => ∏ j, m n j x)
    (fun n x => Finset.prod_nonneg (fun _ _ => l.nn _ _ _)) l.mass
  obtain ⟨ν,hν,b⟩ := law F q (fun n => (a n).nn)
    (by simp only [fun n => (a n).prob]; exact tendsto_const_nhds)
  let E (i : J) := cylinder (fun n => A n i)
  let D := ⋂ i, E i
  have c (i) : E i ∈ cys X (Finset.univ.erase i) :=
    cy_mem (fun n => face_away ((a n).faces i))
  have cd : IsClopen D := ⟨isClosed_iInter (fun i => (c i).1.1),
    isOpen_iInter_of_finite (fun i => (c i).1.2)⟩
  have mem (n) (x : J → X n) : point n x ∈ D ↔ ∀ i, A n i x = 1 :=
    mem_iInter.trans (forall_congr' fun i => cy_point _ n x)
  have vn : 0 < ν D := by
    have mass (n) (x : J → X n) : q n x * checkFn D n x = q n x := by
      by_cases z : q n x = 0
      · simp [z]
      simp [checkFn,hit,(mem n x).mpr ((a n).support _ z)]
    have r := b.clopen cd
    simp only [mass,fun n => (a n).prob] at r
    have u := tendsto_nhds_unique r (tendsto_const_nhds (x:=(1:ℝ)))
    exact pos_of_ne_zero fun eq => by simp [Measure.real,eq] at u
  have mp : 0 < μ D := positive (fun i : J => Finset.univ.erase i) (mono X) (bound X)
    (fun _ e => by obtain ⟨i,u⟩ := e; exact independence l t u)
    (fun i => dominate l t b p (fun n => (a n).dom i)) E
    (fun i => measurableSet_generateFrom (c i)) vn
  have u (n) (x : J → X n) : checkFn D n x = ∏ i, A n i x := by
    by_cases e : ∀ i, A n i x = 1
    · simp [checkFn,hit,(mem n x).mpr e,e]
    have nd := mt (mem n x).mp e
    push Not at e
    obtain ⟨i,r⟩ := e
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (((a n).bit i x).resolve_right r)]
    simp [checkFn,hit,nd]
  refine ⟨μ.real D,ENNReal.toReal_pos mp.ne' (measure_ne_top μ D),?_⟩
  simpa only [u,simplex,observe] using t.clopen cd
end SimplexRemoval.Stone
