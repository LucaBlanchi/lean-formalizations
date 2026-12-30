module

public import Proofs.Trace.Kernel

/-! Vector traces of harmonic projections and finite ranks. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


def trKer (a : Mat (Alg A) n m) (ξ : H) :=
  ENNReal.ofReal (∑ i, (⟪ξ,proj a (PiLp.single 2 i ξ) i⟫_ℂ).re)

theorem dim_eq {M N : Type u} [AddCommGroup M] [Module D M]
    [AddCommGroup N] [Module D N] (L : Dimension D) (e : M ≃ₗ[D] N) :
    L.size M = L.size N :=
  le_antisymm (L.monotone e.toLinearMap e.injective)
    (L.monotone e.symm.toLinearMap e.symm.injective)

theorem free {L : Dimension (Alg A)} (h : Normalized L ξ) (n : ℕ) :
    L.size (Fin n → Alg A) = n := by
  let I : Mat (Alg A) n n := fun i j => if i = j then 1 else 0
  have he : (row I).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨x,?_⟩
    funext j
    change ∑ i, x i * I i j = x j
    simp [I,mul_ite]
  have hi : ∀ i j, ∑ l, I i l * I l j = I i j := by
    intro i j
    simp [I]
  have hh := h.2 n I hi
  rw [he,dim_eq L (Submodule.topEquiv)] at hh
  rw [hh]
  simp [I,inner_self_eq_norm_sq_to_K,h.1]

theorem finite_ker {L : Dimension (Alg A)} (h : Normalized L ξ)
    (a : Mat (Alg A) n m) : L.size (row a).ker ≠ ⊤ :=
  ne_of_lt <| lt_of_le_of_lt (L.monotone _ (row a).ker.subtype_injective)
    (by rw [free h];exact ENNReal.natCast_lt_top _)

theorem finite_range {L : Dimension (Alg A)} (h : Normalized L ξ)
    (a : Mat (Alg A) n m) : L.size (row a).range ≠ ⊤ :=
  ne_of_lt <| lt_of_le_of_lt (L.monotone _ (row a).range.subtype_injective)
    (by rw [free h];exact ENNReal.natCast_lt_top _)

theorem ker_trace {L : Dimension (Alg B)} (hn : Normalized L η)
    {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η) (a : Mat (Alg A) n m) :
    L.size (row (lift f.toRingHom a)).ker = trKer a ξ := by
  rw [ker_target a h,hn.2 _ _ (by
    intro i j
    simp only [lift,← map_mul,← map_sum,p_idem])]
  unfold trKer
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg Complex.re (h.2.2 (p a i i))

theorem ker_trace_self {L : Dimension (Alg A)} (hn : Normalized L ξ)
    (a : Mat (Alg A) n m) :
    L.size (row a).ker = trKer a ξ := by
  rw [ker_source a,hn.2 _ _ (p_idem a)]
  rfl

end CapVolume.Trace
