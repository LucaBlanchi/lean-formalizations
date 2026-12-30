module

public import Proofs.Geo.Costs

/-! Degree-normalized infima for arbitrary families of top homology classes. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Stable

open Degree Profile Spectrum

variable {ι : Type*}

/-- A family of integral top classes with positive covering degrees.
The parameter m records the dimension minus one. -/
structure Family (ι : Type*) (m : ℕ) where
  space : ι → SSet.{u}
  cycle : (i : ι) → Chains ℤ (space i) (m+1)
  degree : ι → ℕ
  positive : ∀ i, 0 < degree i
  generator : ∀ i, Generator (cycle i)

def normalized (d : ι → ℕ) (f : ι → ℝ) :=
  sInf (Set.range fun i => f i / d i)

def Family.weight (F : Family ι m) (R : Type v) [CommRing R] :=
  normalized F.degree fun i => (supportVolume R (F.cycle i):ℝ)

def Family.volume (F : Family ι m) (K : Type v) [NormedCommRing K] :=
  normalized F.degree fun i => basedMass ⊥ (castTo K (F.cycle i))

def Family.Unbounded (F : Family ι m) := ∀ n : ℕ, ∃ i, n < F.degree i

def Family.Fixed (F : Family ι m) (a : ℤ) (C : ℝ) :=
  ∀ i, ∃ y, Multiple (F.cycle i) y a ∧ mass y ≤ C

def Family.Rank (F : Family ι m) (p : ℕ) [Fact p.Prime] (b : ℝ) :=
  ∀ i, Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
    ∃ d ≤ m+1, b * F.degree i ≤ Module.finrank (ZMod p) (Cohomology (ZMod p) (F.space i) d)

variable {F : Family ι m} {f g : ι → ℝ} {a : ℤ} {b C : ℝ}

lemma volume_nonneg {K : Type*} [NormedCommRing K] {z : Chains ℤ X m}
    (h : RelativeCycle ⊥ z) : 0 ≤ basedMass ⊥ (castTo K z) :=
  lower h fun _ _ => nonneg _

lemma normalized_le (d : ι → ℕ) (u : ∀ i, 0 ≤ f i) (i : ι) :
    normalized d f ≤ f i / d i := by
  refine csInf_le ⟨0,?_⟩ ⟨i,rfl⟩
  rintro _ ⟨j,rfl⟩
  exact div_nonneg (u j) (Nat.cast_nonneg _)

lemma le_normalized [Nonempty ι] (d : ι → ℕ) (h : ∀ i, b ≤ f i / d i) :
    b ≤ normalized d f := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i,rfl⟩
  exact h i

lemma normalized_mono [Nonempty ι] (d : ι → ℕ) (u : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : normalized d f ≤ normalized d g :=
  le_normalized d fun i => (normalized_le d u i).trans
    (div_le_div_of_nonneg_right (h i) (Nat.cast_nonneg _))

lemma vanish (v : F.Unbounded) (u : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ C) :
    normalized F.degree f = 0 := by
  obtain ⟨i,_⟩ := v 0
  let _ : Nonempty ι := ⟨i⟩
  refine le_antisymm ?_ (le_normalized _ fun i => div_nonneg (u i) (Nat.cast_nonneg _))
  by_contra! e
  obtain ⟨n,t⟩ := exists_nat_gt (C/normalized F.degree f)
  obtain ⟨j,r⟩ := v n
  have l := (div_lt_iff₀ e).mp (t.trans (Nat.cast_lt.mpr r : (n:ℝ) < F.degree j))
  rw [mul_comm] at l
  exact (not_lt_of_ge (normalized_le _ u j))
    ((div_lt_iff₀ (Nat.cast_pos.mpr (F.positive j))).mpr ((h j).trans_lt l))

end Stable

end CapVolume
