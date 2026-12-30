module

public import Proofs.Geo.Double

/-! All three denominator inequalities and the deep-torsion consequence. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

open Spectrum

def Reduced (A : X.Subcomplex) (c : Chains R X m) :=
  ∀ i ∈ c.support, i ∉ A.obj _

def Three (p b ν h : ℕ) (T : J → ℕ) (s : ℝ) :=
  ((b:ℝ) + deepCount T h + ν*((p:ℝ)^h - h - 1) ≤ s) ∧
  ((b:ℝ) + ∑ j, (1 - ((p:ℝ)^(T j - h))⁻¹)) + ν*((p:ℝ)^h - 1 - h*(1-(p:ℝ)⁻¹)) ≤ s ∧
  (0 < h → ν * (p:ℝ)^h ≤ s)

lemma peak_exists (a : I → ℤ) : ∃ h : ℕ, Highest a h := by
  by_cases t : Nonempty I
  · obtain ⟨i,_,e⟩ := exists_max_image univ a (univ_nonempty_iff.mpr t)
    refine ⟨(a i).toNat,fun j => (e j (mem_univ _)).trans (by omega),fun g => ⟨i,by omega⟩⟩
  exact ⟨0,fun j => False.elim (t ⟨j⟩),by simp⟩

lemma cost_exists (c : Chains ℚ_[p] X m) :
    ∃ (a : c.support → ℤ) (h : ℕ), Costs p c a ∧ Highest a h := by
  let a := fun i : c.support => -(c i).valuation
  obtain ⟨h,t⟩ := peak_exists a
  exact ⟨a,h,fun i => Padic.norm_eq_zpow_neg_valuation
    (Finsupp.mem_support_iff.mp i.property),t⟩

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}
    {z : Chains ℤ_[p] X m} {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

lemma represents_cycle (u : Oriented A z) (w : Represents A z c) : RelativeCycle A c := by
  rw [←mem_cycles]
  have g := (mem_cycles A _).mpr (change_cycle (embed p) u.1)
  simpa using (cycles ℚ_[p] A m).add_mem (relations_le _ _ _ w) g

lemma torsion_bound (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (e : Reduced A c) (q : Costs p c a) (g : Highest a h) :
    Three p (freeCount B m ε) (multiplicity A m) h (exponents r t m ε) (relMass A c) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have d : relMass A c = ∑ i, (p:ℝ)^(a i) := by
    rw [relMass,relativeSupport,filter_true_of_mem e,sum_subtype c.support
      (p:=(· ∈ c.support)) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun i _ => q i
  rw [d]
  exact costs (profile u v ε w q g.1) (peaks (represents_cycle u w) q g) _ hp

lemma deep {ν b : ℕ} {T : J → ℕ} {s : ℝ} (p : ℕ) [Fact p.Prime]
    (hv : 1 ≤ ν) (t : Three p b ν h T s) (g : ∀ i, 0 < T i ∧ b+Fintype.card J ≤ p^(T i)) :
    (b:ℝ) + Fintype.card J ≤ s := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_contra! e
  have u (i : J) : h < T i := by
    by_contra! v
    have d : (b:ℝ)+Fintype.card J ≤ (p:ℝ)^h := by
      exact_mod_cast (g i).2.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos v)
    exact (not_le_of_gt e) (d.trans ((le_mul_of_one_le_left (by positivity)
      (Nat.one_le_cast.mpr hv)).trans (t.2.2 ((g i).1.trans_le v))))
  have q := t.1
  rw [deepCount,filter_true_of_mem (fun i _ => u i),card_univ] at q
  have d : (0:ℝ) ≤ (p:ℝ)^h - h - 1 := by
    have v := power_cutoff _ hp h
    rw [show cutoff 1 h = h+1 by unfold cutoff;omega,zpow_natCast] at v
    push_cast at v;linarith
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ν) d]

end Profile

end CapVolume
