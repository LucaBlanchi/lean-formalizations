module

public import Proofs.Geo.NormVolume
public import Proofs.Geo.Residual

/-! The class setting needs only one direction of the degree test modulo p. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open BoundaryMinors Spectrum

lemma Represents.map {S : Type*} [CommRing S] {z : Chains ℤ X m} {c : Chains R X m}
    (h : Represents z c) (φ : R →+* S) : Represents z (change φ c) := by
  refine ⟨change_cycle φ h.1,?_⟩
  have t := change_rel φ h.2
  rw [map_sub,show change φ (castTo R z) = castTo S z by ext;simp [castTo]] at t
  exact t

variable {z : Chains ℤ X (m+1)}

variable {z : Chains ℤ X (m+1)}

lemma Test.present (w : Test z) (u : RelativeCycle ⊥ z) :
    ∃ (s : Fin (supportVolume R z) → X _⦋m+1⦌) (x : Fin (supportVolume R z) → R),
      Fundamental (incidence X m) w.weight s x := by
  obtain ⟨c,h,t⟩ := minimum (R:=R) u
  obtain ⟨s,x,e,_⟩ := enumerate _ t
  refine ⟨s,x,(packed _ _).mp (by rw [e];exact h.1),?_⟩
  rw [←w.pack_apply,e]
  have r := w.vanishes _ h.2
  rw [map_sub,w.integral,w.unit,Int.cast_one,sub_eq_zero] at r
  exact r

lemma Test.units (w : Test z) (g : Generator z) {I : Type} [Fintype I] (s : I → X _⦋m+1⦌) (x : I → ℤ_[p])
    (v : Fundamental (incidence X m) w.weight s x) :
    ∃ S : Finset I, supportVolume (ZMod p) z ≤ S.card ∧ ∑ i ∈ S, ‖x i‖ = S.card := by
  let S := univ.filter (fun i => PadicInt.toZMod (x i) ≠ 0)
  have f : change PadicInt.toZMod (pack s x) =
      pack (fun i : S => s i) (fun i => PadicInt.toZMod (x i)) := by
    simp only [pack,map_sum,change_single,univ_eq_attach]
    rw [sum_attach S (fun i => Finsupp.single (s i) (PadicInt.toZMod (x i)))]
    exact (sum_subset (subset_univ S) (fun i _ h => by
      have g : PadicInt.toZMod (x i) = 0 := by simpa [S] using h
      rw [g,Finsupp.single_zero])).symm
  have t := ((w.criterion (flat (R:=ℤ_[p]) g) _ _).mp v).map PadicInt.toZMod
  rw [f] at t
  refine ⟨S,?_,?_⟩
  · simpa using (support_le t).trans (pack_count _ _)
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => unit_norm (mem_filter.mp hi).2)]
  simp [S]

lemma Test.reduction_bound (w : Test z) (g : Generator z) :
    Lower (incidence X m) w.weight ℤ_[p] (supportVolume (ZMod p) z : ℝ) := by
  intro I _ s x f
  obtain ⟨S,h,t⟩ := w.units g s x f
  exact (Nat.cast_le.mpr h).trans (t.ge.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)))

lemma Test.lift_minimum (w : Test z) (dim : 2 ≤ m+1) (g : Generator z)
    (t : D (slots (m+1)) (pairs (m+1)) (supportVolume (ZMod p) z) < (p:ℤ)) :
    supportVolume ℚ z ≤ supportVolume (ZMod p) z ∧
    Optimum (incidence X m) w.weight ℤ_[p] (supportVolume (ZMod p) z : ℝ) ∧
    Optimum (incidence X m) w.weight ℚ_[p] (supportVolume (ZMod p) z : ℝ) := by
  obtain ⟨s,x,hx⟩ := w.present (R:=ZMod p) g.1
  obtain ⟨l,h⟩ := parameters _ dim
  have b : Boundary (slots (m+1)) (pairs (m+1)) (incidence X m) :=
    alternating_bound _ (fun x i => CapVolume.face i x)
  obtain ⟨y,hc,r⟩ := lift_prime (Fact.out : p.Prime) l h b
    (by simpa using t) hx.1
  obtain ⟨⟨a,u⟩,⟨z',o⟩⟩ := normalize (p:=p) hc (by rw [r];exact hx)
  have := size_lower l h (supportVolume (ZMod p) z)
  exact ⟨by simpa using (w.least g.1 (flat g)).2 s a u,
    attain_of_lower (w.reduction_bound g) (by omega) z' o (Fintype.card_fin _)⟩

end Degree

end CapVolume
