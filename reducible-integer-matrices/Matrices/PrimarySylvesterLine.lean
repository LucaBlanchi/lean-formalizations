module

public import Matrices.PrimarySylvesterDimension
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section


/-! The rational Sylvester cokernel as a line over the residue field in §4. -/
namespace Matrices
open Matrix Polynomial Module
noncomputable section

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]} {m : ℕ}

omit [DecidableEq κ] in
theorem sylvesterAction_annihilator (hB : B.charpoly = f) (C : Matrix κ κ K) :
    aeval (sylvesterAction B C) f = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨Y,rfl⟩ := (LinearMap.range (sylvester B C)).mkQ_surjective x
  rw [sylvesterAction_aeval, ← hB, Matrix.aeval_self_charpoly, Matrix.zero_mul, map_zero]
  rfl

def sylvesterResidueAction (hB : B.charpoly = f) (C : Matrix κ κ K) :
    AdjoinRoot f →ₐ[K] Module.End K (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)) :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval (sylvesterAction B C)) (by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, sylvesterAction_annihilator hB, zero_mul])

omit [DecidableEq κ] in
theorem sylvesterResidueAction_mk (hB : B.charpoly = f) (C : Matrix κ κ K) (p : K[X]) :
    sylvesterResidueAction hB C (AdjoinRoot.mk f p) = aeval (sylvesterAction B C) p := rfl

theorem primary_sylvester_line (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly K (fromBlocks B Z 0 C) = f ^ (m+2)) :
    ∃ e : AdjoinRoot f ≃ₗ[K] (Matrix ι κ K ⧸ LinearMap.range (sylvester B C)),
      (∀ p : K[X], e (AdjoinRoot.mk f p) =
        (LinearMap.range (sylvester B C)).mkQ (aeval B p * Z)) ∧
      ∀ a b, e (a*b) = sylvesterResidueAction hB C a (e b) := by
  let Q := Matrix ι κ K ⧸ LinearMap.range (sylvester B C)
  let z : Q := (LinearMap.range (sylvester B C)).mkQ Z
  let ρ := sylvesterResidueAction hB C
  let L : AdjoinRoot f →ₗ[K] Q :=
    { toFun := fun a => ρ a z
      map_add' := by intro a b; rw [map_add, LinearMap.add_apply]
      map_smul' := by intro c a; rw [map_smul, LinearMap.smul_apply]; rfl }
  have hz : z ≠ 0 := fun h =>
    primary_sylvester_not_mem hf hB hC hA ((Submodule.Quotient.mk_eq_zero _).mp h)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
    apply AdjoinRoot.mk_eq_zero.mpr
    apply dvd_of_primary_annihilation (A := sylvesterAction B C) (m := 1) hf hz
    · rw [sylvesterAction_annihilator hB, pow_one]
      rfl
    · exact ha
  have hm : f.Monic := hB ▸ B.charpoly_monic
  let _ := hm.finite_adjoinRoot
  have hd : finrank K (AdjoinRoot f) = finrank K Q :=
    finrank_quotient_span_eq_natDegree.trans (primary_sylvester_finrank hf hB hC hA).symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  refine ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩, ?_, ?_⟩
  · intro p
    exact sylvesterAction_aeval B C Z p
  · intro a b
    change ρ (a*b) z = ρ a (ρ b z)
    rw [map_mul, Module.End.mul_apply]

end
end Matrices
