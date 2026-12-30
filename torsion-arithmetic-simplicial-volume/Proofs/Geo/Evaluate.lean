module

public import Proofs.Geo.Normal

/-! Evaluation of exterior cochains on products of chains. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def read (f : X _⦋m⦌ → R) : Chains ℤ X m →ₗ[ℤ] R :=
  Finsupp.linearCombination ℤ f

@[simp] lemma read_unit (f : X _⦋m⦌ → R) (x : X _⦋m⦌) : read f (unit x) = f x := by
  simp [read,unit]

lemma tile_read {f : X _⦋m⦌ → R} {g : Y _⦋n⦌ → R} (a : Normal f) (b : Normal g)
    (x : X _⦋m⦌) (y : Y _⦋n⦌) (w : (grid m n) _⦋d⦌) :
    exterior d f g (tile x y w) = if Aligned w then f x * g y else 0 := by
  have t : exterior d f g (tile x y w) =
      f (act x (front m (X:=standard m) w.1)) * g (act y (back n (X:=standard n) w.2)) := by
    erw [←show act (act x w.1) (segment m d 0) = _ from act_twice x w.1 _,
      ←show act (act y w.2) (segment n d (d-n)) = _ from act_twice y w.2 _]
    rfl
  rw [t]
  split
  · rename_i h
    rw [h.1,h.2,act_apex,act_apex]
  rename_i h
  by_contra v
  exact h ⟨rigid _ (a _ x _ (left_ne_zero_of_mul v)),rigid _ (b _ y _ (right_ne_zero_of_mul v))⟩

lemma product_read (e : m+n=d) {f : X _⦋m⦌ → R} {g : Y _⦋n⦌ → R} (a : Normal f) (b : Normal g)
    (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    read (exterior d f g) (cross d (unit x) (unit y)) = f x * g y := by
  have r (c : Chains ℤ (grid m n) d) :
      read (exterior d f g) (push (tile x y) c) = score c • (f x * g y) := by
    induction c using induction_cell with
    | zero => simp
    | add c l h u => rw [map_add,map_add,h,u,map_add,add_smul]
    | smul i t h => rw [map_smul,map_smul,h,map_smul,smul_assoc]
    | base i =>
      rw [push_unit,read_unit,tile_read a b,score_unit]
      split <;> simp
  rw [cross,apply_unit,r,score_rules e,one_smul]

lemma eval_cross (e : m+n=d) {f : X _⦋m⦌ → R} {g : Y _⦋n⦌ → R} (a : Normal f) (b : Normal g)
    (x : Chains ℤ X m) (y : Chains ℤ Y n) :
    read (exterior d f g) (cross d x y) = read f x * read g y := by
  induction x using induction_cell with
  | zero => simp
  | add x u i j => rw [map_add,LinearMap.add_apply,map_add,i,j,map_add,add_mul]
  | smul i t h => rw [map_smul,LinearMap.smul_apply,map_smul,h,map_smul,smul_mul_assoc]
  | base x =>
    induction y using induction_cell with
    | zero => simp
    | add y v i j => rw [map_add,map_add,i,j,map_add,mul_add]
    | smul i t h => rw [map_smul,map_smul,h,map_smul,mul_smul_comm]
    | base y => rw [product_read e a b,read_unit,read_unit]

end External

end CapVolume
