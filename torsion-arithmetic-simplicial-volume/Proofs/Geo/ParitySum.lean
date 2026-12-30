module

public import Proofs.Geo.Deep

/-! Both torsion contributions occur exactly once for either choice of parity. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

def largest (B : ℕ → ℕ) (m : ℕ) := max (freeCount B m 0) (freeCount B m 1)

def torsionCount (r : ℕ → ℕ) (m : ℕ) := ∑ d ∈ range (m+1), r d

lemma factors_count (a : r 0 = 0) (b : r (m+1) = 0) (ε : ℕ) (h : ε ≤ 1) :
    Fintype.card (Factors r m ε) = torsionCount r m := by
  unfold Factors
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum,Fintype.card_fin,sum_add_distrib]
  let f (d : ℕ) := if d%2 = ε then 0 else r d
  have g : (∑ i : degrees m ε, r (i.val+1)) = ∑ d ∈ range (m+1), f d := by
    have e : (∑ d ∈ range (m+1), f (d+1)) = ∑ d ∈ range (m+1), f d := by
      have u := sum_range_succ' f (m+1)
      rw [sum_range_succ f (m+1),show f (m+1) = 0 by simp [f,b],show f 0 = 0 by simp [f,a],
        add_zero,add_zero] at u
      exact u.symm
    rw [←e,←sum_subtype (degrees m ε) (p:=(· ∈ degrees m ε)) (fun _ => Iff.rfl)
      (fun d => r (d+1)),degrees,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    split_ifs <;> omega
  rw [g,←sum_subtype (degrees m ε) (p:=(· ∈ degrees m ε)) (fun _ => Iff.rfl) r,
    degrees,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold f;split <;> simp

lemma exact_max (v : Complete p X m B r t) (a : r 0 = 0) (b : r (m+1) = 0) :
    max (fieldSum p X m 0) (fieldSum p X m 1) = largest B m + torsionCount r m := by
  rw [field_eq v,field_eq v,factors_count a b 0 (by decide),factors_count a b 1 (by decide),
    largest,max_add_add_right]

lemma deep_max (u : Oriented A z) (v : Complete p X m B r t) (a : r 0 = 0) (b : r (m+1) = 0)
    (g : ∀ d ≤ m, ∀ i, largest B m + torsionCount r m ≤ p^(t d i)) :
    (↑(max (fieldSum p X m 0) (fieldSum p X m 1)):ℝ) ≤ basedMass A (change (embed p) z) := by
  have q (ε : ℕ) (h : ε ≤ 1) (e : freeCount B m ε ≤ largest B m) :
      (fieldSum p X m ε:ℝ) ≤ basedMass A (change (embed p) z) := by
    apply residual_lower u v
    intro i
    rw [factors_count a b ε h]
    apply (Nat.add_le_add_right e _).trans
    rcases i with ⟨j,l|l⟩
    · exact g _ (degree_mem j).1 l
    have w : j.val+1 ≤ m := by
      have n := l.isLt
      have := (degree_mem j).1
      by_contra v
      have n' : r (j.val+1) = 0 := (congrArg r (by omega : j.val+1 = m+1)).trans b
      omega
    exact g _ w l
  rw [Nat.cast_max]
  exact max_le (q 0 (by decide) (le_max_left _ _)) (q 1 (by decide) (le_max_right _ _))

end Profile

end CapVolume
