module

public import Proofs.Parabola
public import Proofs.RawTip

@[expose] public section
namespace EhrhartCaps
open Filter Set
variable {ι : Type} {D b : ℕ}

theorem unimod_id : Unimod (LinearEquiv.refl ℝ (ι → ℝ)) := fun _ => Iff.rfl
theorem unimod_neg : Unimod (LinearEquiv.neg ℝ (M:=ι → ℝ)) :=
  fun x => ⟨fun h => by simpa using (show Grid (-x) from h).neg,Grid.neg⟩

namespace Cut

def shift (C : Cut ι) (p : ι → ℝ) := C.place (LinearEquiv.refl ℝ _) p
def flip (C : Cut ι) := C.place (LinearEquiv.neg ℝ) 0

theorem flip_cap (C : Cut ι) (x : ι → ℝ) : x ∈ C.flip.cap ↔ -x ∈ C.cap := by
  change -(x-0) ∈ C.cap ↔ _
  rw [sub_zero]

theorem flip_far (C : Cut ι) (x : ι → ℝ) : x ∈ C.flip.beyond ↔ -x ∈ C.beyond := by
  change -(x-0) ∈ C.beyond ↔ _
  rw [sub_zero]

theorem shift_cap (C : Cut ι) (p : ι → ℝ) : (C.shift p).cap = (p+·) '' C.cap := by
  rw [shift,cap_place];rfl

theorem shift_far (C : Cut ι) (p x : ι → ℝ) :
    x ∈ (C.shift p).beyond ↔ x-p ∈ C.beyond := Iff.rfl

theorem recedes {C : Cut ι} {w : ι → ℝ} (h : Reach C w)
    {P : Set (ι → ℝ)} (hp : Polytope P D) :
    ∀ᶠ u : ℝ in atTop, ∀ x ∈ P, x + u • w ∈ C.beyond := by
  obtain ⟨s,rfl,_⟩ := hp
  have ha : ∀ᶠ u : ℝ in atTop, ∀ x ∈ (s:Set (ι → ℝ)), x + u • w ∈ C.beyond :=
    s.finite_toSet.eventually_all.mpr fun x _ => h x
  filter_upwards [ha] with u he
  intro x hx
  have h' : (fun y => y + u • w) '' convexHull ℝ (s:Set (ι → ℝ)) ⊆ C.beyond := by
    rw [hull_image]
    · apply convexHull_min _ C.beyond_convex
      rintro _ ⟨y,hy,rfl⟩;exact he y hy
    · intro a b r t ht
      rw [smul_add,smul_add,add_add_add_comm,←add_smul,ht,one_smul]
  exact h' ⟨x,hx,rfl⟩

theorem recedes_start {C : Cut ι} {w : ι → ℝ} (h : Reach C (-w))
    {P : Set (ι → ℝ)} (hp : Polytope P D) :
    ∀ᶠ u : ℝ in atTop, P ⊆ (C.shift (u • w)).beyond := by
  filter_upwards [recedes h hp] with u hu
  intro x hx
  rw [shift_far]
  simpa [sub_eq_add_neg] using hu x hx

theorem recedes_pair {C T : Cut ι} {v w : ι → ℝ} (h : Reach C (v-w)) (ht : T.Regular D) :
    ∀ᶠ u : ℝ in atTop, (T.shift (u • v)).cap ⊆ (C.shift (u • w)).beyond := by
  filter_upwards [recedes h ht.cap] with u hu
  rw [shift_cap]
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [shift_far, add_comm,add_sub_assoc,← smul_sub]
  exact hu x hx

theorem recedes_flip {C T : Cut ι} {v w : ι → ℝ} (h : Reach C (-v-w)) (ht : T.Regular D) :
    ∀ᶠ u : ℝ in atTop, (T.shift (u • v)).flip.cap ⊆ (C.shift (u • w)).beyond := by
  filter_upwards [recedes h (ht.place unimod_neg Grid.zero).cap] with u hu
  intro x hx
  rw [flip_cap,shift_cap] at hx
  obtain ⟨y,hy,e⟩ := hx
  rw [shift_far,←neg_neg x,←e,neg_add,add_comm,add_sub_assoc,←smul_neg,←smul_sub]
  exact hu (-y) ((flip_cap _ _).mpr (by simpa))

end Cut

def aux (ι : Type) := box ι (-1) 1

theorem aux_poly [Finite ι] : Polytope (aux ι) 1 := by
  simpa [aux] using box_poly (ι:=ι) (-1) 1 (by decide)

theorem aux_neg {x : ι → ℝ} (h : x ∈ aux ι) : -x ∈ aux ι := by
  intro i
  simp only [Pi.neg_apply]
  exact ⟨neg_le_neg (h i).2,neg_le.mpr (h i).1⟩

theorem arrange [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (c : Fin b → Cut ι) (hr : ∀ s, (c s).Regular D) (h : ∀ s, Deep (c s) (Pi.single i 1)) :
    ∃ C : Fin b → Cut ι,
      (∀ s, (C s).Regular D) ∧ (∀ s, L (C s).cap = L (c s).cap) ∧
      (∀ s k q, Cut.Tip k q (c s) → Cut.Tip k q (C s)) ∧
      (∀ s, aux ι ⊆ (C s).beyond) ∧
      (∀ s t, s ≠ t → (C t).cap ⊆ (C s).beyond) ∧
      (∀ s t, (C t).flip.cap ⊆ (C s).beyond) := by
  choose e he h1 h2 h3 using fun s => aim hij s (h s)
  let T (s : Fin b) := (c s).place (e s) 0
  have ht (s : Fin b) : (T s).Regular D := (hr s).place (he s) Grid.zero
  let U (u : ℝ) (s : Fin b) := (T s).shift (u • vertex i j s)
  have he' : ∀ᶠ u : ℝ in atTop, (∀ s, aux ι ⊆ (U u s).beyond) ∧
      (∀ s t, s ≠ t → (U u t).cap ⊆ (U u s).beyond) ∧
      (∀ s t, (U u t).flip.cap ⊆ (U u s).beyond) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact eventually_all.mpr fun s => Cut.recedes_start (reach_place _ _ _ (h1 s)) aux_poly
    · exact eventually_all.mpr fun s => eventually_all.mpr fun t =>
        eventually_all.mpr fun ne => Cut.recedes_pair (reach_place _ _ _ (h2 s t ne)) (ht t)
    · exact eventually_all.mpr fun s => eventually_all.mpr fun t =>
        Cut.recedes_flip (reach_place _ _ _ (h3 s t)) (ht t)
  obtain ⟨u,hu⟩ := large_nat he'
  refine ⟨U u,fun s => (ht s).place unimod_id ((vertex_grid _ _ _).mul u),?_,?_,hu⟩
  · intro s
    exact (Cut.count_place _ _ _ unimod_id ((vertex_grid i j s).mul u)).trans
      (Cut.count_place _ _ _ (he s) Grid.zero)
  · intro s k q ht
    exact (ht.place (he s) Grid.zero).place unimod_id ((vertex_grid _ _ _).mul u)

end EhrhartCaps
