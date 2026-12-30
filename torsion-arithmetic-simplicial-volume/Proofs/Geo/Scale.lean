module

public import Proofs.Geo.ModStep

/-! A small cycle of nonzero degree provides upper bounds away from its prime divisors. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

open Spectrum

def Multiple (z y : Chains ℤ X m) (a : ℤ) :=
  RelativeCycle ⊥ y ∧ y - a • z ∈ relations ℤ ⊥ m

variable {z y : Chains ℤ X m} {a : ℤ}

lemma Multiple.scale (h : Multiple z y a) (b : R) (t : b * (a:R) = 1) :
    Represents z (b • castTo R y) := by
  refine ⟨(mem_cycles _ _).mp ((cycles R ⊥ m).smul_mem _ ((mem_cycles _ _).mpr
    (change_cycle _ h.1))),?_⟩
  have e := change_rel (Int.castRingHom R) h.2
  rw [map_sub,change_smul] at e
  have g := (relations R ⊥ m).smul_mem b e
  rw [smul_sub,smul_smul,show b * (Int.castRingHom R) a = 1 from t,one_smul] at g
  exact g

lemma scale_support (b : R) (y : Chains ℤ X m) :
    (b • castTo R y).support ⊆ y.support := by
  intro i hi
  by_contra e
  exact Finsupp.mem_support_iff.mp hi (by simp [castTo,Finsupp.notMem_support_iff.mp e])

lemma Multiple.card (h : Multiple z y a) (b : R) (t : b * (a:R) = 1) :
    supportVolume R z ≤ y.support.card :=
  (support_le (h.scale b t)).trans (card_le_card (scale_support _ _))

lemma integral_cost (c : Chains ℤ_[p] X m) : relMass ⊥ c ≤ c.support.card := by
  rw [empty_mass]
  exact (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => PadicInt.norm_le_one _)).trans_eq (by simp)

lemma field_upper {c : Chains ℤ_[p] X m} (h : Represents z c) :
    basedMass ⊥ (castTo ℚ_[p] z) ≤ relMass ⊥ c :=
  (upper (h.map (embed p))).trans_eq (embed_mass _ _)

lemma Multiple.good (h : Multiple z y a) (t : ¬(p:ℤ) ∣ a) :
    supportVolume (ZMod p) z ≤ y.support.card ∧
    basedMass ⊥ (castTo ℤ_[p] z) ≤ y.support.card ∧
    basedMass ⊥ (castTo ℚ_[p] z) ≤ y.support.card := by
  have g : (a:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp t
  have f : IsUnit (a:ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (BoundaryMinors.unit_norm (by rwa [map_intCast]))
  let b := (↑f.unit⁻¹ : ℤ_[p])
  have e := h.scale b (by simp [b])
  have r := (integral_cost _).trans (Nat.cast_le.mpr (card_le_card (scale_support b y)))
  exact ⟨h.card _ (inv_mul_cancel₀ g),(upper e).trans r,(field_upper e).trans r⟩

end Degree

end CapVolume
