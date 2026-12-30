module

public import Proofs.Geo.Split

/-! Sphere homology by adjoining one open suspension coordinate at a time. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


structure Stage (U : Set X) (z : Sc A X n) : Prop where
  basis : Basis U z
  acyclic : ∀ i, i ≠ n → High A U i

def seed (X : Type) [TopologicalSpace X] : Sc A X 0 := cell (empty X)

theorem no_chain {c : Sc A X (n+1)} (h : Inside ∅ c) : c = 0 := by
  ext x
  by_contra v
  exact h x (Finsupp.mem_support_iff.mpr v) (StdSimplex.single 0)

lemma Stage.start : Stage ∅ (seed (A:=A) X) := by
  refine ⟨⟨fun _ _ z => isEmptyElim z,trivial,?_,?_⟩,?_⟩
  · intro c _ _
    have e : c = c (empty X) • seed X := by
      ext x
      rw [eq_empty x]
      simp [seed,cell]
    exact ⟨_,by rw [sub_eq_zero.mpr e]; exact fills_zero _⟩
  · rintro a ⟨c,h,e⟩
    rw [no_chain h,map_zero] at e
    simpa [seed,cell] using congrArg (fun w : Sc A X 0 => w (empty X)) e.symm
  rintro (_|i) h
  · contradiction
  intro c hc _
  rw [no_chain hc]
  exact fills_zero _

lemma Cycle.sub {c d : Sc A X m} (h : Cycle c) (k : Cycle d) : Cycle (c-d) := by
  cases m with
  | zero => trivial
  | succ m => simp [Cycle] at *; rw [h,k,sub_self]

lemma inside_zero (U : Set X) : Inside U (0 : Sc A X m) := by simp [Inside,Carries]

lemma Stage.next {a b : Sc A X (n+1)} (p : Cover U V)
    (hu : Contraction U) (hv : Contraction V)
    (ha : Inside U a) (hb : Inside V b) (e : bd a = bd b)
    (h : Stage (U ∩ V) (bd a)) : Stage (U ∪ V) (a-b) := by
  refine ⟨cover_basis p hu.high hv.high ha hb e h.basis,?_⟩
  rintro (_|i) hne
  · intro c _ ec
    exact (hu.high c (fun _ _ z => isEmptyElim z) ec).mono Set.subset_union_left
  exact cover_high p hu.high hv.high (h.acyclic _ (by omega))

lemma Stage.neg {z : Sc A X m} (h : Stage U z) : Stage U (-z) := by
  have hn : Inside U (-z) := by simpa only [neg_one_smul] using h.basis.1.smul (-1:A)
  refine ⟨⟨hn,?_,?_,?_⟩,h.acyclic⟩
  · simpa only [zero_sub] using (show Cycle (0 : Sc A X m) by
      cases m <;> simp [Cycle]).sub h.basis.2.1
  · intro c hc ec
    obtain ⟨r,t⟩ := h.basis.2.2.1 _ hc ec
    exact ⟨-r,by simpa using t⟩
  intro r hr
  apply neg_eq_zero.mp
  apply h.basis.2.2.2
  simpa using hr

end CyclicBar.Geo
