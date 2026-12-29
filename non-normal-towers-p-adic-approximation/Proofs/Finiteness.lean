module

public import Proofs.TorsionCoeff
public import Proofs.CellularCover
import Mathlib.RingTheory.Localization.Submodule

/-! Finiteness of torsion over ℤ[1/p] and finite generation of the
cohomology of every finite cellular cover. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {p : ℕ} [hp : Fact p.Prime] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
  (inv : Inverted p R)

omit hp in
lemma ring_noeth (inv : Inverted p R) : IsNoetherianRing R := by
  have : IsLocalization (Submonoid.powers (p:ℤ)) R := inv
  exact IsLocalization.isNoetherianRing (Submonoid.powers (p:ℤ)) _ inferInstance

include inv in
lemma gen_order (x : Submodule.torsion R A) :
    ∃ n : ℕ, n.Coprime p ∧ n • x = 0 := by
  obtain ⟨n,h,he⟩ := (fullTor inv x).property
  exact ⟨n,h,Subtype.ext he⟩

include inv in
lemma multiple (x : Submodule.torsion R A) (r : R) :
    r • x ∈ AddSubgroup.zmultiples x := by
  have : IsLocalization (Submonoid.powers (p:ℤ)) R := inv
  obtain ⟨n,co,kill⟩ := gen_order inv x
  obtain ⟨⟨a,_,k,rfl⟩,he⟩ := IsLocalization.surj (Submonoid.powers (p:ℤ)) r
  change r * algebraMap ℤ R ((p:ℤ)^k) = algebraMap ℤ R a at he
  have hx : p^k • (r • x) = a • x := by
    rw [←natCast_zsmul, Nat.cast_pow,←IsScalarTower.algebraMap_smul R,
      ←mul_smul,mul_comm,he,IsScalarTower.algebraMap_smul]
  have hy : n • (r • x) = 0 := by rw [smul_comm n r,kill,smul_zero]
  have hi := scalar_bezout (co.symm.pow_left k) hy
  rw [hx,←mul_smul] at hi
  exact ⟨_,hi⟩

include inv in
lemma tor_finite [Module.Finite R A] : Finite (Submodule.torsion R A) := by
  have := ring_noeth inv
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R:=R) (M:=Submodule.torsion R A)
  have gen (i : Fin n) : Finite (AddSubgroup.zmultiples (s i)) := by
    obtain ⟨m,co,kill⟩ := gen_order inv (s i)
    have pos : 0 < m := Nat.pos_of_ne_zero (fun h => hp.out.ne_one (by simpa [h] using co))
    exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,pos,kill⟩).finite_zmultiples
  apply Finite.of_surjective (fun z : ∀ i, AddSubgroup.zmultiples (s i) => ∑ i, (z i).val)
  intro x
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show x ∈ Submodule.span R (Set.range s) by rw [hs];trivial)
  exact ⟨fun i => ⟨_,multiple inv (s i) (c i)⟩,hc⟩

namespace Cells.Window

variable {E I J K : Type} [Group E] [Finite J] (W : Window E R I J K)
  (H : Subgroup E) [H.FiniteIndex] [IsNoetherianRing R]

lemma finite_cohomology : Module.Finite R (W.cohomology H) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (E ⧸ H)
  unfold cohomology
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

lemma finite_downstairs : Module.Finite R (W.deck.downstairs H) := by
  have := W.finite_cohomology H
  exact Module.Finite.equiv (W.coverEquiv H)

end Cells.Window
end NonNormalTower
