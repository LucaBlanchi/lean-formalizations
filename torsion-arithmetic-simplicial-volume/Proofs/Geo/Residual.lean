module

public import Proofs.Geo.Orientation

/-! Top homology modulo p from the adjacent integral group. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

lemma divide (x : Chains ℤ X m) (h : castTo (ZMod p) x = 0) :
    ∃ b, (p:ℤ) • b = x := by
  refine ⟨x.mapRange (fun a => a/(p:ℤ)) (by simp),?_⟩
  ext j
  have t : (x j : ZMod p) = 0 := DFunLike.congr_fun h j
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t)

lemma divide_cycle (x : Chains ℤ X m) (a : ℤ) (e : a ≠ 0)
    (h : RelativeCycle ⊥ (a • x)) : RelativeCycle ⊥ x := by
  cases m with
  | zero => trivial
  | succ m =>
    rw [absolute,map_smul] at h
    rw [absolute]
    ext i
    have q := DFunLike.congr_fun h i
    exact (mul_eq_zero.mp (show a * bd ℤ x i = 0 from q)).resolve_left e

lemma lift_cycle (c : Chains (ZMod p) X (m+1)) (h : RelativeCycle ⊥ c)
    (u : Unramified p X m) :
    ∃ y : Chains ℤ X (m+1), RelativeCycle ⊥ y ∧ castTo (ZMod p) y = c := by
  let v : Chains ℤ X (m+1) := c.mapRange (fun a => (a.val:ℤ)) (by simp)
  have f : castTo (ZMod p) v = c := by ext;simp [castTo,v]
  have g : castTo (ZMod p) (bd ℤ v) = 0 := by
    unfold castTo at f ⊢
    rw [bd,change_linear,f]
    exact (absolute _).mp h
  obtain ⟨b,t⟩ := divide _ g
  have j : (p:ℤ) • b ∈ relations ℤ ⊥ m := (fills _).mpr ⟨v,t.symm⟩
  have k := divide_cycle b (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    ((mem_cycles _ _).mp (relations_le _ _ _ j))
  obtain ⟨a,rfl⟩ := (fills _).mp (u b k j)
  refine ⟨v - (p:ℤ) • a,(absolute _).mpr ?_,?_⟩
  · rw [map_sub,map_smul,t,sub_self]
  unfold castTo at f ⊢
  rw [map_sub,change_smul,f]
  simp

lemma residual {z : Chains ℤ X (m+1)} (g : Generator z) (u : Unramified p X m) :
    Generates (castTo (ZMod p) z) := by
  intro c h
  obtain ⟨y,e,rfl⟩ := lift_cycle c h u
  obtain ⟨a,d⟩ := g.2.1 y e
  exact ⟨a,by simpa [castTo] using change_rel (Int.castRingHom (ZMod p)) d⟩

end Degree

end CapVolume
