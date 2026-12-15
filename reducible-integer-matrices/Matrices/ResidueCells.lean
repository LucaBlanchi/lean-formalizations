module

public import Matrices.CellBall
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory Metric
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (L : Submodule ℤ E) (x : ι → E) {q T : ℝ} {K : Set E}

def residueRegion (q : ℝ) (K : Set E) := ⋃ i, cosetRegion L (x i) q K

def distinctResidues (q : ℝ) : Prop :=
  ∀ i j, ∀ z ∈ L, x i - x j = q • z → i = j

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem residueRegion_finite (hq : 0 < q) (hk : Bornology.IsBounded K) :
    (residueRegion L x q K).Finite :=
  Set.finite_iUnion fun i => cosetRegion_finite L (x i) hq hk

theorem residueRegion_card (hq : 0 < q) (hk : Bornology.IsBounded K)
    (hx : distinctResidues L x q) :
    (residueRegion L x q K).ncard = ∑ i, (cosetRegion L (x i) q K).ncard := by
  rw [residueRegion, Set.ncard_iUnion_of_finite (fun i => cosetRegion_finite L (x i) hq hk),
    finsum_eq_sum_of_fintype]
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨_,u,hu,heu⟩ ⟨_,v,hv,hev⟩
  apply hij
  refine hx i j (v-u) (L.sub_mem hv hu) ?_
  rw [smul_sub, sub_eq_sub_iff_add_eq_add]
  exact (heu.trans hev.symm).trans (add_comm _ _)

variable [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem residueRegion_convex (hk : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hi : closedBall 0 1 ⊆ K) (hq : 0 < q) (ht : q*latticeCellRadius L ≤ T)
    (hx : distinctResidues L x q) :
    let θ := (Fintype.card ι : ℝ) / q ^ finrank ℝ E
    θ * (T-q*latticeCellRadius L)^finrank ℝ E * μ.real K / ZLattice.covolume L μ ≤
      ((residueRegion L x q (T • K)).ncard : ℝ) ∧
    ((residueRegion L x q (T • K)).ncard : ℝ) ≤
      θ * (T+q*latticeCellRadius L)^finrank ℝ E * μ.real K / ZLattice.covolume L μ := by
  have hp := ZLattice.covolume_pos L μ
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (cosetRegion_convex L (x i) μ hk hc hi hq ht).1)
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (cosetRegion_convex L (x i) μ hk hc hi hq ht).2)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.sum_mul] at h₁ h₂
  dsimp only
  rw [residueRegion_card L x hq (hk.smul₀ T) hx, Nat.cast_sum]
  constructor
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [h₂]

end Matrices
