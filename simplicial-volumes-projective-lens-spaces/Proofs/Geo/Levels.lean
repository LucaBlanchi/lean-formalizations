module

public import Proofs.Geo.Fundamental

/-! Continuous barycentric levels indexed by subsets of vertices. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

variable (s : Finset (Fin n)) (x : Body n)
def lo : ℝ :=
  univ.inf' (univ_nonempty (α:=Option (Fin n))) fun i =>
    i.elim 1 fun a => if a ∈ s then x.weights a else 1

def hi : ℝ :=
  univ.sup' (univ_nonempty (α:=Option (Fin n))) fun i =>
    i.elim 0 fun a => if a ∈ s then 0 else x.weights a

def gap : ℝ := max (lo s x - hi s x) 0

lemma lo_iff {t : ℝ} : t ≤ lo s x ↔ t ≤ 1 ∧ ∀ i ∈ s, t ≤ x.weights i := by
  rw [lo,le_inf'_iff]
  constructor
  · intro h
    exact ⟨h none (mem_univ _), fun i p => by simpa [p] using h (some i) (mem_univ _)⟩
  rintro ⟨l,h⟩ (_|i) _
  · exact l
  by_cases p : i ∈ s
  · simpa [p] using h i p
  simpa [p] using l

lemma hi_iff {t : ℝ} : hi s x ≤ t ↔ 0 ≤ t ∧ ∀ i ∉ s, x.weights i ≤ t := by
  rw [hi,sup'_le_iff]
  constructor
  · intro h
    exact ⟨h none (mem_univ _), fun i p => by simpa [p] using h (some i) (mem_univ _)⟩
  rintro ⟨l,h⟩ (_|i) _
  · exact l
  by_cases p : i ∈ s
  · simpa [p] using l
  simpa [p] using h i p

lemma lo_le {i : Fin n} (p : i ∈ s) : lo s x ≤ x.weights i := ((lo_iff s x).mp le_rfl).2 _ p
lemma le_hi {i : Fin n} (p : i ∉ s) : x.weights i ≤ hi s x := ((hi_iff s x).mp le_rfl).2 _ p
lemma hi_nn : 0 ≤ hi s x := ((hi_iff s x).mp le_rfl).1
lemma gap_nn : 0 ≤ gap s x := le_max_right _ _
lemma gap_pos : 0 < gap s x ↔ hi s x < lo s x := by simp [gap,sub_pos]

lemma gap_cont (s : Finset (Fin n)) : Continuous (gap s) := by
  have l : Continuous (lo s) := by
    apply Continuous.finset_inf'_apply
    rintro (_|i) _
    · exact continuous_const
    by_cases h : i ∈ s <;> simp [h] <;> fun_prop
  have g : Continuous (hi s) := by
    apply Continuous.finset_sup'_apply
    rintro (_|i) _
    · exact continuous_const
    by_cases h : i ∈ s <;> simp [h] <;> fun_prop
  exact (l.sub g).max continuous_const

lemma gap_unique {s t : Finset (Fin n)} (hs : 0 < gap s x) (ht : 0 < gap t x)
    (h : s.card = t.card) : s=t := by
  apply (gap_pos _ _).mp at hs
  apply (gap_pos _ _).mp at ht
  rcases le_total (hi t x) (hi s x) with e|e
  · refine eq_of_subset_of_card_le ?_ h.ge
    intro i p
    by_contra q
    exact hs.not_ge ((lo_le _ _ p).trans ((le_hi _ _ q).trans e))
  symm
  refine eq_of_subset_of_card_le ?_ h.le
  intro i p
  by_contra q
  exact ht.not_ge ((lo_le _ _ p).trans ((le_hi _ _ q).trans e))

lemma some_gap (x : Body n) : ∃ s : Finset (Fin n), s.Nonempty ∧ 0 < gap s x := by
  let s := univ.filter (fun i => 0 < x.weights i)
  have he : s.Nonempty := by
    by_contra h
    have q (i) : x.weights i = 0 := le_antisymm (le_of_not_gt fun t =>
      h ⟨i,mem_filter.mpr ⟨mem_univ _,t⟩⟩) (x.weights_nonneg i)
    have z := x.total_of_fintype
    simp [q] at z
  refine ⟨s,he,(gap_pos _ _).mpr ?_⟩
  have h : hi s x ≤ 0 := (hi_iff _ _).mpr ⟨le_rfl,fun i p => le_of_not_gt fun q =>
    p (mem_filter.mpr ⟨mem_univ _,q⟩)⟩
  apply lt_of_le_of_lt h
  rw [lo,lt_inf'_iff]
  rintro (_|i) _
  · exact one_pos
  by_cases p : i ∈ s
  · simpa [p] using (mem_filter.mp p).2
  simp [p]

end CyclicBar.Geo
