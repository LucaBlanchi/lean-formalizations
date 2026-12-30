module

public import Proofs.Geo.Levels

/-! Equivariant levels of a labelled simplex and compatibility with all faces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

variable (f : Fin n ↪o Fin m) (s : Finset (Fin n)) (x : Body n)
lemma mapped_weight (i : Fin n) : (reindex f x).weights (f i) = x.weights i :=
  Finsupp.mapDomain_apply_of_injective f.injective _ _

lemma missing_weight (i : Fin m) (e : i ∉ Set.range f) : (reindex f x).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ e

lemma lo_map : lo (s.map f.toEmbedding) (reindex f x) = lo s x := by
  apply eq_of_forall_le_iff
  intro t
  rw [lo_iff,lo_iff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun i q => by rw [←mapped_weight f]; exact h _ (mem_map.mpr ⟨i,q,rfl⟩)⟩
  rintro ⟨p,h⟩
  refine ⟨p,?_⟩
  intro i hi
  obtain ⟨a,q,rfl⟩ := mem_map.mp hi
  change _ ≤ (reindex f x).weights (f a)
  rw [mapped_weight]
  exact h a q

lemma hi_map : hi (s.map f.toEmbedding) (reindex f x) = hi s x := by
  apply eq_of_forall_ge_iff
  intro t
  rw [hi_iff,hi_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro i q
    rw [← mapped_weight f]
    exact h _ (fun e => q ((mem_map' _).mp e))
  rintro ⟨p,h⟩
  refine ⟨p,?_⟩
  intro i hi
  by_cases q : i ∈ Set.range f
  · obtain ⟨a,rfl⟩ := q
    rw [mapped_weight]
    exact h a (fun e => hi (mem_map.mpr ⟨a,e,rfl⟩))
  rw [missing_weight f x i q]
  exact p

lemma gap_map : gap (s.map f.toEmbedding) (reindex f x) = gap s x := by
  rw [gap,gap,hi_map,lo_map]

lemma gap_range (t : Finset (Fin m)) (p : 0 < gap t (reindex f x)) :
    ∃ s : Finset (Fin n), s.map f.toEmbedding = t := by
  refine ⟨univ.filter (fun i => f i ∈ t),?_⟩
  ext i
  constructor
  · intro l
    obtain ⟨a,h,rfl⟩ := mem_map.mp l
    exact (mem_filter.mp h).2
  intro l
  have v := ((hi_nn _ _).trans_lt ((gap_pos _ _).mp p)).trans_le (lo_le _ _ l)
  have e : i ∈ Set.range f := by
    by_contra q
    rw [missing_weight f x _ q] at v
    exact (lt_irrefl _ v)
  obtain ⟨a,rfl⟩ := e
  exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩

def shade (v : Fin n → ZMod (2*r)) (s : Finset (Fin n)) :=
  if h : s.Nonempty then phase (v (s.min' h)) else 0

def height (v : Fin n → ZMod (2*r)) (x : Body n) (k : ℕ) :=
  ∑ s : Finset (Fin n), if s.card = k then gap s x • shade v s else 0

omit [NeZero r] in
lemma height_cont (v : Fin n → ZMod (2*r)) (k : ℕ) :
    Continuous (fun x => height v x k) := by
  apply continuous_finsetSum
  intro s _
  split_ifs
  · exact (gap_cont s).smul continuous_const
  exact continuous_const

omit [NeZero r] in
lemma shade_map (v : Fin m → ZMod (2*r)) :
    shade v (s.map f.toEmbedding) = shade (v ∘ f) s := by
  by_cases p : s.Nonempty
  · have q : (s.map f.toEmbedding).Nonempty := p.map
    have e : (s.map f.toEmbedding).min' q = f (s.min' p) := by
      apply le_antisymm (min'_le _ _ (mem_map.mpr ⟨_,min'_mem _ p,rfl⟩))
      obtain ⟨a,h,rfl'⟩ := mem_map.mp (min'_mem _ q)
      rw [←rfl']
      exact f.monotone (min'_le _ _ h)
    rw [shade,shade,dite_eq_left p,dite_eq_left q,e]
    rfl
  simp [shade,not_nonempty_iff_eq_empty.mp p]

omit [NeZero r] in
lemma height_map (v : Fin m → ZMod (2*r)) (k : ℕ) :
    height v (reindex f x) k = height (v ∘ f) x k := by
  let g : Finset (Fin n) → Finset (Fin m) := fun s => s.map f.toEmbedding
  unfold height
  rw [← sum_subset (subset_univ (univ.image g)) (by
    intro t _ h
    have z : gap t (reindex f x) = 0 := by
      refine le_antisymm (le_of_not_gt fun p => h ?_) (gap_nn _ _)
      obtain ⟨s,e⟩ := gap_range f x t p
      exact mem_image.mpr ⟨s,mem_univ _,e⟩
    simp [z])]
  rw [sum_image (Finset.map_injective _).injOn]
  simp only [card_map,gap_map,shade_map]

end CyclicBar.Geo
