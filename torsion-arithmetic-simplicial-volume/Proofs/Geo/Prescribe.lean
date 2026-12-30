module

public import Proofs.Geo.Price

/-! The arithmetic portion of the prescription theorem at an exceptional prime. -/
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

variable {z : Chains ℤ X (m+1)} {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}

lemma price_floor (g : Generator z) (v : Precision p z) (u : Reading p X (m+1) B r t)
    (ε : ℕ) (hk : 0 < k) {s : ℝ} (f : s ≤ Profile.multiplicity ⊥ (X:=X) (m+1) * (p:ℝ)^k)
    (h : s ≤ freeCount B (m+1) ε + (deepCount (exponents r t (m+1) ε) (k-1):ℝ)) :
    s ≤ basedMass ⊥ (castTo ℚ_[p] z) := by
  apply lower g.1
  intro c e
  obtain ⟨a,l,b,q⟩ := cost_exists c
  have w : Profile.Represents ⊥ (castTo ℤ_[p] z) c := by rw [Profile.Represents,cast_trans];exact e.2
  have d := torsion_bound (orientation g v) u ε w
    (fun i _ => Set.notMem_empty i) b q
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rcases le_or_gt k l with t|t
  · exact f.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) t)
      (Nat.cast_nonneg _)).trans (d.2.2 (hk.trans_le t)))
  apply le_trans _ d.1
  have r : (0:ℝ) ≤ (p:ℝ)^l - l - 1 := by
    have e := power_cutoff _ hp l
    rw [show cutoff 1 l = l+1 by unfold cutoff;omega,zpow_natCast] at e
    push_cast at e;linarith
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) r)
  apply h.trans
  apply add_le_add le_rfl
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (by omega : l ≤ k-1) (mem_filter.mp hi).2⟩

lemma prescribed (g : Generator z) (v : Precision p z) (u : Reading p X (m+1) B r t)
    (ε : ℕ) (hk : 0 < k) {a : ℤ} {y : Chains ℤ X (m+1)}
    (d : Multiple z y ((p:ℤ)^k*a)) (j : ¬(p:ℤ) ∣ a)
    (s : y.support.card ≤ Profile.multiplicity ⊥ (X:=X) (m+1))
    (h : Profile.multiplicity ⊥ (X:=X) (m+1) * p^k ≤
      freeCount B (m+1) ε + deepCount (exponents r t (m+1) ε) (k-1)) :
    basedMass ⊥ (castTo ℚ_[p] z) = Profile.multiplicity ⊥ (X:=X) (m+1) * (p:ℝ)^k ∧
    freeCount B (m+1) ε + deepCount (exponents r t (m+1) ε) 0 ≤ supportVolume (ZMod p) z ∧
    (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) := by
  refine ⟨le_antisymm ?_ (price_floor g v u ε hk le_rfl (by exact_mod_cast h)),
    depth_support g v u ε,lower_integral g⟩
  apply (d.denominator j).trans
  rw [mul_comm _ ((p:ℝ)^k)]
  exact mul_le_mul_of_nonneg_left ((field_cost _).trans (Nat.cast_le.mpr s)) (by positivity)

end Degree

end CapVolume
