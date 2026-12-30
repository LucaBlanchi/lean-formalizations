module

public import Proofs.Geo.Torsion
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The lower growth bound and the comparison of support and p-adic norm. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sv_slice (l : Local A p) (e : p ∣ r) (k : ℕ) :
    2^k * sv A r 1 ≤ sv A r (k+1) := by
  obtain ⟨c,g,m⟩ := sv_min A r (k+1)
  exact (slice_three l e (fun _ f => sv_le f) k c g).trans_eq m

lemma nv_slice (e : p ∣ r) (k : ℕ) :
    2^k * nv ℤ_[p] r 1 ≤ nv ℤ_[p] r (k+1) :=
  le_nv (slice_three_size e (fun _ f => nv_le f) k)

lemma sv_basic (l : Local A p) (e : p ∣ r) (k : ℕ) : 2^k ≤ sv A r k := by
  obtain ⟨c,g,m⟩ := sv_min A r k
  exact (support_min l e _ g).trans_eq m

lemma sv_log (l : Local A p) (e : p ∣ r) (d : p^a ∣ r)
    (φ : A →+* ZMod (p^a)) (k : ℕ) :
    2^k * max 2 (a * Real.logb 2 p - 1) ≤ (sv A r (k+1) : ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  have h : (p:ℝ)^a ≤ 2^(sv A r 1 + 1) := by exact_mod_cast torsion_sv d φ l e
  have v := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,
    Nat.cast_add,Nat.cast_one] at v
  have b : (2:ℝ) ≤ sv A r 1 := by exact_mod_cast (show 2 ≤ sv A r 1 from sv_basic l e 1)
  have f : (2:ℝ)^k * sv A r 1 ≤ sv A r (k+1) := by exact_mod_cast sv_slice l e k
  apply le_trans _ f
  exact mul_le_mul_of_nonneg_left (max_le b (by linarith)) (by positivity)

lemma sv_lower (ha : 0 < a) (hb : 0 < b) (d : p^a ∣ r) (k : ℕ) :
    2^k * max 2 (min a b * Real.logb 2 p - 1) ≤ (sv (ZMod (p^b)) r (k+1) : ℝ) :=
  sv_log (finite p hb) (dvd_trans (dvd_pow_self _ ha.ne') d)
    ((pow_dvd_pow _ (min_le_left _ _)).trans d) (ZMod.castHom (pow_dvd_pow _ (min_le_right _ _)) _) _

lemma coeff_support {B : Type} [CommRing B] (φ : A →+* B) (z : Sc A X n) :
    (coeff φ z).support ⊆ z.support := by
  intro i h
  exact Finsupp.mem_support_iff.mpr fun e => Finsupp.mem_support_iff.mp h (by simp [e])

lemma unit_terms (z : Sc ℤ_[p] X n) :
    ((coeff PadicInt.toZMod z).support.card : ℝ) ≤ size z := by
  let s := (coeff PadicInt.toZMod z).support
  calc
    _ = ∑ _x ∈ s, (1:ℝ) := by simp [s]
    _ ≤ ∑ x ∈ s, ‖z x‖ := by
      refine sum_le_sum fun i hi => ?_
      have t := (padic p).detects (z i) (Finsupp.mem_support_iff.mp hi)
      exact (PadicInt.isUnit_iff.mp t).symm.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (coeff_support _ _) (fun _ _ _ => norm_nonneg _)

lemma sv_le_nv (p : ℕ) [Fact p.Prime] (r : ℕ) [NeZero r] (k : ℕ) :
    (sv (ZMod p) r k : ℝ) ≤ nv ℤ_[p] r k :=
  le_nv fun z h => le_trans (Nat.cast_le.mpr (sv_le (coeff_basis PadicInt.toZMod h))) (unit_terms z)

lemma nv_lower (e : p ∣ r) (k : ℕ) :
    2^k * max 2 (Real.logb 2 p - 1) ≤ nv ℤ_[p] r (k+1) := by
  apply le_trans _ (sv_le_nv p _ _)
  simpa using sv_log (A:=ZMod p) (a:=1) ⟨RingHom.id _,fun _ h => isUnit_iff_ne_zero.mpr h⟩
    e (by simpa) (ZMod.castHom (by simp) _) k

end CyclicBar.Geo
