module

public import Proofs.Geo.Families

/-! Top generators over torsion-free coefficient rings via integer coordinates. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

lemma coordinates [Module.IsTorsionFree ℤ R] (x : I → R) :
    ∃ (n : ℕ) (u : Fin n → R) (v : Fin n → I → ℤ),
      (∀ i, ∑ j, u j * (v j i:R) = x i) ∧
      ∀ y : I → ℤ, ∑ i, x i * (y i:R) = 0 → ∀ j, ∑ i, v j i * y i = 0 := by
  let M := Submodule.span ℤ (Set.range x)
  let t : I → M := fun i => ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩
  let _ : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Set.finite_range x)
  let b := Module.finBasis ℤ M
  refine ⟨_,fun j => (b j).val,fun j i => b.coord j (t i),fun i => ?_,fun y h j => ?_⟩
  · have g := congrArg M.subtype (b.sum_repr (t i))
    rw [map_sum] at g
    apply Eq.trans _ g
    apply sum_congr rfl
    intro k _
    dsimp only; rw [b.coord_apply,map_smul,zsmul_eq_mul,mul_comm]
    rfl
  rw [pack_rel y x] at h
  have g : ∑ i, y i • t i = (0:M) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h
  have w := congrArg (b.coord j) g
  rw [map_sum,map_zero] at w
  exact Eq.trans (sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]) w

lemma decompose [Module.IsTorsionFree ℤ R] (c : Chains R X (m+1)) (h : RelativeCycle ⊥ c) :
    ∃ (n : ℕ) (u : Fin n → R) (y : Fin n → Chains ℤ X (m+1)),
      (∀ i, RelativeCycle ⊥ (y i)) ∧ ∑ i, u i • castTo R (y i) = c := by
  let s := fun i : c.support => i.val
  let x := fun i : c.support => c i.val
  obtain ⟨n,u,v,g,t⟩ := coordinates x
  have q : pack s x = c := unpack c
  refine ⟨n,u,fun i => pack s (v i),fun i => (packed s _).mpr (fun j => ?_),?_⟩
  · exact t (fun k => incidence X m (s k) j) ((packed s x).mp (q.symm ▸ h) j) i
  apply Eq.trans _ q
  simp only [pack_change]; simp only [pack,smul_sum,Finsupp.smul_single,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [←Finsupp.single_finsetSum,g]

variable {z : Chains ℤ X (m+1)}

lemma flat [Module.IsTorsionFree ℤ R] (g : Generator z) : Generates (castTo R z) := by
  intro c h
  obtain ⟨n,u,y,e,t⟩ := decompose c h
  choose a v using fun i => g.2.1 (y i) (e i)
  refine ⟨∑ i, u i * (a i:R),?_⟩
  rw [←t,sum_smul,←sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [mul_smul,←smul_sub]
  apply Submodule.smul_mem
  simpa [castTo] using change_rel (Int.castRingHom R) (v i)

end Degree

end CapVolume
