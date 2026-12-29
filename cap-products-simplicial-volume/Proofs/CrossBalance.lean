module

public import Proofs.CrossPair

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

theorem cls_sub {x : X _⦋q⦌} (hx : x ∈ A.obj _) (r : D) : G.cls x r = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, r, rfl⟩))

theorem cls_equiv (g : Γ) (x : X _⦋q⦌) (r : D) :
    G.cls (G.act g x) r = G.cls x (r * (G.ρ g).val) := by
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨g,x,r,rfl⟩))

theorem cls_closed (q : ℕ) (r : D) :
    Closed ℤ (fun x : X _⦋q⦌ => G.cls x r) := by
  intro x
  have h : (G.targetRel q).mkQ (edge x r) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, r, rfl⟩)
  simp only [edge, map_sum, map_zsmul] at h
  exact h

def test (a : G.coc d) (q : ℕ) (x : X _⦋n⦌) : D →ₗ[ℤ] G.Output q where
  toFun := fun r => a.val (front d x) • G.cls (back q x) r
  map_add' := by intros; simp only [map_add, smul_add]
  map_smul' := by
    intro k r
    simp only [RingHom.id_apply, map_zsmul, smul_comm _ k]

theorem test_equiv (a : G.coc d) (q : ℕ) (g : Γ) (x : X _⦋n⦌) (r : D) :
    G.test a q (G.act g x) r = G.test a q x ((G.ρ g⁻¹).val * r * (G.ρ g).val) := by
  have hf : front d (G.act g x) = G.act g (front d x) := G.natural g x (segment d n 0)
  have hb : back q (G.act g x) = G.act g (back q x) := G.natural g x (segment q n (n-q))
  change a.val _ • G.cls _ r = a.val _ • G.cls _ _
  rw [hf, hb, a.property.2, G.cls_equiv, mul_smul, ← map_smul, smul_eq_mul, mul_assoc]

def testChain (a : G.coc d) (q n : ℕ) : Ch D X n →ₗ[ℤ] G.Output q :=
  Finsupp.lsum ℤ (G.test a q)

theorem test_single (a : G.coc d) (q : ℕ) (x : X _⦋n⦌) (r : D) :
    G.testChain a q n (Finsupp.single x r) =
      a.val (front d x) • G.cls (back q x) r := by
  rw [testChain, Finsupp.lsum_single]
  rfl

theorem test_zero (a : G.coc d) (q n : ℕ) :
    G.source n ≤ (G.testChain a q n).ker := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, G.test_single,
      G.cls_sub (x := back q x) (A.map (segment q n (n-q)).op hx), smul_zero]
  · rintro _ ⟨g,x,r,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, testChain,
      Finsupp.lsum_single, Finsupp.lsum_single, G.test_equiv]

theorem weighted (a : G.coc d) (c : Ch D X m) (q : ℕ) :
    G.read c q (G.eval c d a) = G.testChain a q m c := by
  rw [testChain, Finsupp.lsum_apply, Finsupp.sum,
    ← Finset.sum_attach c.support (fun x => G.test a q x (c x))]
  change ∑ j : c.support, G.cls (back q j.val) (a.val (front d j.val) * c j.val) = _
  rw [Finset.univ_eq_attach]
  refine sum_congr rfl fun j _ => ?_
  exact map_smul (G.cls (back q j.val)) (a.val (front d j.val)) (c j.val)

end Deck

end
end CapVolume
