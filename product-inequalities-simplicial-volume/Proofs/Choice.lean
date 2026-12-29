module

public import Proofs.Rectangle

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section

variable {a b p q n : ℕ}

abbrev V (a b : ℕ) := Fin a × Fin b

def region (x : Fin p → Fin a) (y : Fin q → Fin b) : Finset (V a b) :=
  Finset.univ.image fun z : Fin p × Fin q => (x z.1,y z.2)

theorem mem_region (x : Fin p → Fin a) (y : Fin q → Fin b) (i : Fin p) (j : Fin q) :
    (x i,y j) ∈ region x y := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩

theorem mem_region_iff {x : Fin p → Fin a} {y : Fin q → Fin b} {z : V a b} :
    z ∈ region x y ↔ ∃ i j, (x i,y j) = z := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,_,e⟩ := mem_image.mp h
    exact ⟨i,j,e⟩
  · rintro ⟨i,j,rfl⟩; exact mem_region _ _ i j

theorem face_rows (x : Fin (p+1) → Fin a) (y : Fin q → Fin b) (i : Fin (p+1)) :
    region (x ∘ i.succAbove) y ⊆ region x y := by
  intro z hz
  obtain ⟨k,j,rfl⟩ := mem_region_iff.mp hz
  exact mem_region _ _ _ _

theorem face_cols (x : Fin p → Fin a) (y : Fin (q+1) → Fin b) (i : Fin (q+1)) :
    region x (y ∘ i.succAbove) ⊆ region x y := by
  intro z hz
  obtain ⟨k,j,rfl⟩ := mem_region_iff.mp hz
  exact mem_region _ _ _ _

/-- A consistent choice of cone points. The empty set is assigned an
unused dummy point so that no proof terms enter the recursion. -/
structure Pick (a b : ℕ) where
  get : Finset (V a b) → V a b
  mem : ∀ s, s.Nonempty → get s ∈ s
  persist : ∀ s t, t ⊆ s → get s ∈ t → get t = get s

def Pick.first (w : Pick a b) (z : V a b) : Pick a b where
  get s := if z ∈ s then z else w.get s
  mem s hs := by split; assumption; exact w.mem _ hs
  persist s t ht h := by
    by_cases hz : z ∈ s
    · simp [hz] at h; simp [h,hz]
    · have h' : z ∉ t := fun e => hz (ht e)
      simp [hz] at h
      simp [hz,h',w.persist s t ht h]

def Pick.any (z : V a b) : Pick a b :=
  let e := Fintype.equivFin (V a b)
  letI : LinearOrder (V a b) := LinearOrder.lift' e e.injective
  { get := fun s => if hs : s.Nonempty then s.min' hs else z
    mem := by intro s hs; simp [hs]; exact min'_mem _ _
    persist := by
      intro s t ht h
      have ht' : t.Nonempty := ⟨_,h⟩
      have hs := ht'.mono ht
      simp only [dite_eq_left hs,dite_eq_left ht'] at h ⊢
      exact @le_antisymm _ (inferInstance : LinearOrder (V a b)).toPartialOrder _ _ (min'_le _ _ h) (min'_le _ _ (ht (min'_mem _ _))) }

variable (w : Pick a b)

theorem Pick.exists_point (x : Fin (p+1) → Fin a) (y : Fin (q+1) → Fin b) :
    ∃ i j, (x i,y j) = w.get (region x y) :=
  mem_region_iff.mp (w.mem _ ⟨_,mem_region _ _ 0 0⟩)

end
end ProductVolume.Singular.Rectangle
