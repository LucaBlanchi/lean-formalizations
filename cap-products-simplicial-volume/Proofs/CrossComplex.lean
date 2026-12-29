module

public import Proofs.MeasuredDefs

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

def balanced (n : ℕ) : Submodule D (Ch D X n) :=
  Submodule.span D {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span D {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r * (G.ρ g).val)}

def bd (n : ℕ) : Ch D X (n+1) →ₗ[D] Ch D X n :=
  Finsupp.linearCombination D (fun x => edge x 1)

def cycles : (n : ℕ) → Submodule D (Ch D X n) := fun n => match n with
  | 0 => ⊤
  | n+1 => (G.balanced n).comap (bd n)

def hom (q : ℕ) := (G.cycles q).map (G.targetRel q).mkQ

theorem bd_single (x : X _⦋n+1⦌) (r : D) :
    bd n (Finsupp.single x r) = edge x r := by
  rw [bd, Finsupp.linearCombination_single]
  unfold edge
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm r, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem bd_edge (x : X _⦋n+2⦌) (r : D) : bd n (edge x r) = 0 := by
  unfold edge
  rw [map_sum]
  simp only [map_zsmul, bd_single]
  exact δ_closed ℤ (fun y : X _⦋n⦌ => Finsupp.single y r) x

theorem balanced_cycles (n : ℕ) : G.balanced n ≤ G.cycles n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rw [cycles]
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,hx,r,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, bd_single]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [← Int.cast_smul_eq_zsmul D]
      apply Submodule.smul_mem
      exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨_, A.map (skip n i).op hx, r, rfl⟩)
    · rintro _ ⟨g,x,r,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, bd_single, bd_single,
        edge, edge, ← sum_sub_distrib]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [← Int.cast_smul_eq_zsmul D, ← Int.cast_smul_eq_zsmul D, ← smul_sub, show face i (G.act g x) = G.act g (face i x)
        from G.natural g x (skip n i)]
      apply Submodule.smul_mem
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨g,face i x,r,rfl⟩)

theorem rel_cycles (n : ℕ) : G.targetRel n ≤ G.cycles n := by
  refine sup_le (G.balanced_cycles n) (Submodule.span_le.mpr ?_)
  rintro _ ⟨x,r,rfl⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    rw [SetLike.mem_coe, cycles, Submodule.mem_comap, bd_edge]
    exact zero_mem _

theorem exacts_le (d : ℕ) : G.exacts d ≤ G.coc d := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨δ_closed _ _, ?_⟩
    intro g x
    rw [δ, δ, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show face i (G.act g x) = G.act g (face i x) from G.natural g x (skip d i), ha,
       smul_mul_assoc]

end Deck

end
end CapVolume
