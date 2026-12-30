module
public import Proofs.Wilson.Similarity
public import Mathlib.FieldTheory.Minpoly.Finite

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

abbrev Label (F : Type) [Field F] := Module.End F (Dual F (F × F))

theorem rescale {T : Label F} (h : fits L a b T) (u : Fˣ) :
    fits L a b (u.val • T) := by
  obtain ⟨P,hP⟩ := h
  let S : K ≃ₗ[F] K := LinearEquiv.smulOfNeZero F K u.val⁻¹ (inv_ne_zero u.ne_zero)
  let R := S.prodCongr (LinearEquiv.refl F K)
  have he (x y : K × K) :
      bracket (net L a) (R x) (R y) = (u.val)⁻¹ • bracket (net L a) x y := by
    apply LinearMap.ext
    intro l
    rw [LinearMap.smul_apply,br,br,← map_smul]
    congr 1
    change ev a l * ((u.val⁻¹ • x.1) * y.2 - x.2 * (u.val⁻¹ • y.1)) = _
    simp only [det,Algebra.smul_def]; ring
  refine ⟨P.trans R,fun x y => ?_⟩
  rw [LinearMap.smul_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,he,
    map_smul,smul_inv_smul₀ u.ne_zero,hP]

theorem fits_nonzero (hl : L ≠ 0) {T : Label F} (h : fits L a b T) : T ≠ 0 := by
  obtain ⟨P,hP⟩ := h
  intro e
  apply hl
  apply LinearMap.ext
  intro x
  have hh := DFunLike.congr_fun (hP (1,0) (0,x)) (1,0)
  rw [fst] at hh
  simpa [e,det] using hh.symm

variable [FiniteDimensional F K] [Finite K]

theorem count_roots (hl : L ≠ 0) (a : K) (T : Label F) :
    Nat.card {b : K // fits L a b T} ≤ finrank F K := by
  by_cases h : Nonempty {b : K // fits L a b T}
  · obtain ⟨b,hb⟩ := h.some
    let A := (minpoly F b).aroots K
    have mem (c : {b : K // fits L a b T}) : c.val ∈ A.toFinset :=
      Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
        ⟨minpoly.ne_zero (IsIntegral.of_finite F b),root hl hb c.property⟩)
    have hcard := Nat.card_le_card_of_injective
      (fun c : {b : K // fits L a b T} => (⟨c.val, mem c⟩ : ↥A.toFinset))
      (fun _ _ e => Subtype.ext (congrArg (fun z : ↥A.toFinset => z.val) e))
    rw [Nat.card_eq_fintype_card (α := ↥A.toFinset), Fintype.card_coe] at hcard
    exact hcard.trans ((Multiset.toFinset_card_le A).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (minpoly.natDegree_le b))))
  let _ := not_nonempty_iff.mp h
  simp

end WordTests.Wilson
