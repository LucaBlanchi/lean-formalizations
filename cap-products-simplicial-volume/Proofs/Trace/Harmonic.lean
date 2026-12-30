module

public import Proofs.Trace.Orth

/-! Cohomology dimensions via harmonic matrices, without closed-range assumptions. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


def harm {E : Type u} [Star E] (a : Mat E n m) (b : Mat E m k) : Mat E m (k+n) :=
  fun i => Fin.append (b i) (dagger a i)

abbrev Coh (a : Mat D n m) (b : Mat D m k) :=
  (row b).ker ⧸ (row a).range.comap (row b).ker.subtype

theorem sub_size {M : Type u} [AddCommGroup M] [Module D M]
    (L : Dimension D) {U W : Submodule D M} (h : W ≤ U) :
    L.size (W.comap U.subtype) = L.size W :=
  dim_eq L (Submodule.comapSubtypeEquivOfLe h)

theorem quo_size {M : Type u} [AddCommGroup M] [Module D M]
    (L : Dimension D) {U W : Submodule D M} (h : W ≤ U) :
    L.size U = L.size (U ⧸ W.comap U.subtype) + L.size W := by
  let S := W.comap U.subtype
  rw [← sub_size L h,add_comm]
  exact L.add S.subtype S.mkQ S.subtype_injective S.mkQ_surjective
    (by rw [LinearMap.exact_iff,Submodule.ker_mkQ,Submodule.range_subtype])

theorem ker_coh (L : Dimension D) {a : Mat D n m} {b : Mat D m k}
    (h : ∀ i j, ∑ l, a i l * b l j = 0) :
    L.size (row b).ker = L.size (Coh a b) + L.size (row a).range := by
  exact quo_size L (row_zero a b h)

variable (a : Mat (Alg A) n m) (b : Mat (Alg A) m k)

theorem harm_iff (x : Fin m → Alg A) :
    x ∈ (row (harm a b)).ker ↔ x ∈ (row b).ker ∧ x ∈ (row (dagger a)).ker := by
  simp only [LinearMap.mem_ker,funext_iff,Pi.zero_apply]
  constructor
  · intro h
    constructor
    · intro i
      simpa [row,harm] using h (Fin.castAdd n i)
    · intro i
      simpa [row,harm] using h (Fin.natAdd k i)
  · rintro ⟨hb,ha⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa [row,harm] using hb i
    · simpa [row,harm] using ha i

theorem ker_harm (L : Dimension (Alg A))
    (h : ∀ i j, ∑ l, a i l * b l j = 0) :
    L.size (row b).ker = L.size (row (harm a b)).ker + L.size (row a).range := by
  let U := (row b).ker
  let g := (row (dagger a)).domRestrict U
  have he : g.ker = (row (harm a b)).ker.comap U.subtype := by
    ext x
    change x.val ∈ (row (dagger a)).ker ↔ x.val ∈ (row (harm a b)).ker
    rw [harm_iff,and_iff_right x.property]
  have hl : (row (harm a b)).ker ≤ U := fun _ h => ((harm_iff a b _).mp h).1
  rw [L.rank_null g, he,sub_size L hl]
  exact congrArg (_ + ·) (image_size L a U (row_zero a b h))

theorem harm_size {L : Dimension (Alg A)} (hn : Normalized L ξ)
    (h : ∀ i j, ∑ l, a i l * b l j = 0) :
    L.size (Coh a b) = L.size (row (harm a b)).ker := by
  apply (ENNReal.add_left_inj (finite_range hn a)).mp
  rw [← ker_coh L h, ← ker_harm a b L h]

theorem lift_harm (f : Alg A →⋆ₐ[ℂ] Alg B) :
    harm (lift f.toRingHom a) (lift f.toRingHom b) = lift f.toRingHom (harm a b) := by
  funext i
  refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
  · simp [harm,lift]
  · simp [harm,lift,dagger,map_star]

theorem cohomology_trace {L : Dimension (Alg B)} (hn : Normalized L η)
    {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η)
    (hz : ∀ i j, ∑ l, a i l * b l j = 0) :
    L.size (Coh (lift f.toRingHom a) (lift f.toRingHom b)) = trKer (harm a b) ξ := by
  rw [harm_size _ _ hn (lift_zero _ hz),lift_harm,ker_trace hn h]

end CapVolume.Trace
