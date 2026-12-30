module

public import Proofs.Cross.External

/-! Bilinear external products of singular chains. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def joinChains (d : ℕ) :
    Sc A X m →ₗ[A] Sc A Y n →ₗ[A] Sc A (X × Y) d :=
  applyCell fun x => applyCell fun y => Stair.extCell d x y

lemma join_cell (x : Sing X m) (y : Sing Y n) :
    joinChains (A:=A) i (cell x) (cell y) = Stair.extCell i x y := by
  rw [joinChains,applyCell_cell,applyCell_cell]

lemma expand_sum (c : Sc A X m) : ∑ x ∈ c.support, c x • cell x = c := by
  simp [cell]
  exact Finsupp.sum_single c

lemma expand_induction {P : Sc A X m → Prop} (c : Sc A X m)
    (u : ∀ x, P (cell x)) (e : P 0) (t : ∀ x y, P x → P y → P (x+y))
    (v : ∀ (a : A) x, P x → P (a • x)) : P c := by
  rw [←expand_sum c]
  apply sum_induction _ _ t e
  intro i _
  exact v _ _ (u _)

lemma join_bd (c : Sc A X (m+1)) (z : Sc A Y (n+1)) (e : m+n = i+1) :
    bd (joinChains (i+2) c z) = joinChains (i+1) (bd c) z +
      (-1:A)^m • joinChains (i+1) c (bd z) := by
  induction c using expand_induction with
  | e => simp
  | t x y h g =>
    simp only [map_add,LinearMap.add_apply,h,g,smul_add]
    abel
  | v a x h =>
    simp only [map_smul,LinearMap.smul_apply,h,smul_add]
    rw [smul_comm a ((-1:A)^m)]
  | u x =>
    induction z using expand_induction with
    | e => simp
    | t y w h g =>
      simp only [map_add,h,g,smul_add]
      abel
    | v a y h =>
      simp only [map_smul,h,smul_add]
      rw [smul_comm a ((-1:A)^m)]
    | u y =>
      rw [join_cell,Stair.ext_bd _ _ e,bd_cell,bd_cell]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,join_cell]

lemma join_cycle (c : Sc A X (m+1)) (z : Sc A Y (n+1)) (e : m+n = i+1)
    (h : Cycle c) (g : Cycle z) : Cycle (joinChains (i+2) c z) := by
  change bd _ = 0
  rw [join_bd _ _ e,show bd c = 0 from h,show bd z = 0 from g]
  simp

lemma join_empty_l (x : Sc A X 0) (z : Sc A Y n) : joinChains i x z = 0 := by
  rw [←expand_sum x,←expand_sum z]
  simp [map_sum,LinearMap.sum_apply,join_cell,Stair.extCell]

lemma join_empty_r (x : Sc A X m) (z : Sc A Y 0) : joinChains i x z = 0 := by
  rw [←expand_sum x,←expand_sum z]
  simp [map_sum,LinearMap.sum_apply,join_cell,Stair.extCell]

lemma join_left_fill (c : Sc A X (m+1)) (z : Sc A Y (n+1)) (e : m+n = i)
    (h : Fills Set.univ c) (g : Cycle z) : Fills Set.univ (joinChains (i+1) c z) := by
  obtain ⟨x,_,rfl⟩ := h
  refine ⟨joinChains _ x z,inside_univ _,?_⟩
  rw [join_bd _ _ (by omega : m+1+n = i+1),show bd z = 0 from g]
  simp

lemma join_right_fill (c : Sc A X (m+1)) (z : Sc A Y (n+1)) (e : m+n = i)
    (h : Cycle c) (g : Fills Set.univ z) : Fills Set.univ (joinChains (i+1) c z) := by
  obtain ⟨y,_,rfl⟩ := g
  refine ⟨(-1:A)^m • joinChains _ c y,inside_univ _,?_⟩
  rw [map_smul,join_bd _ _ (by omega : m+(n+1) = i+1),show bd c = 0 from h]
  simp [smul_smul,sign_sq]

end CyclicBar.Geo
