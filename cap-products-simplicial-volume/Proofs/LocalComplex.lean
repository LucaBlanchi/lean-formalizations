module

public import Proofs.LocalRead

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

namespace Transport
variable (S : Transport X R t)

private theorem double_zero (n : ℕ) (f : ℕ → ℕ → V)
    (hf : ∀ i j, i ≤ j → f i j = f (j+1) i) :
    (∑ i ∈ range (n+3), ∑ j ∈ range (n+2), (-1:R)^i • (-1:R)^j • f i j) = 0 := by
  let g := fun p : ℕ × ℕ => (-1:R)^p.1 • (-1:R)^p.2 • f p.1 p.2
  have neg (i j : ℕ) (h : i ≤ j) : g (i,j) + g (j+1,i) = 0 := by
    unfold g
    dsimp only
    rw [← hf i j h, pow_succ, mul_neg, mul_one, neg_smul,
      smul_comm ((-1:R)^j) ((-1:R)^i), add_neg_cancel]
  rw [← sum_product (range (n+3)) (range (n+2)) g]
  let swap := fun p : ℕ × ℕ => if p.1 ≤ p.2 then (p.2+1,p.1) else (p.2,p.1-1)
  refine sum_involution (fun p _ => swap p) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp only [swap]
    split
    · exact neg _ _ ‹_›
    · rw [add_comm]
      convert neg j (i-1) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  · rintro ⟨i,j⟩ _ _
    dsimp only [swap]
    split <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  · rintro ⟨i,j⟩ h
    simp only [mem_product, mem_range] at h
    dsimp only [swap]
    split <;> simp only [mem_product, mem_range] <;> omega
  · rintro ⟨i,j⟩ _
    dsimp only [swap]
    split <;> dsimp only <;> split <;> apply Prod.ext <;> dsimp only <;> omega

private theorem starts (i j : ℕ) (h : i ≤ j) :
    (if start j < i then start j else start j+1) =
    (if start i < j+1 then start i else start i+1) := by
  unfold start; split_ifs <;> omega

theorem diff_closed (a : X _⦋n⦌ → Fin t → R) :
    S.diff (n+1) (S.diff n a) = 0 := by
  funext x
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_sum,
    Pi.zero_apply]
  refine double_zero (R := R) n (fun i j => S.go x (start i) 0
    (S.go (face i x) (start j) 0 (a (face j (face i x))))) ?_
  intro i j h
  rw [face_face x i j h,
    S.go_face x i (start j) 0 ((start_le _).trans (by omega)) (by omega),
    S.go_face x (j+1) (start i) 0 ((start_le _).trans (by omega)) (by omega),
    start_iff, start_iff, S.trans, S.trans, starts i j h]

theorem edge_closed (x : X _⦋n+2⦌) (v : Fin t → R) :
    Finsupp.lsum R (S.edge (q := n)) (S.edge x v) = 0 := by
  unfold edge
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul,
    Finsupp.lsingle_apply, Finsupp.lsum_single, smul_sum]
  refine double_zero (R := R) n (fun i j => Finsupp.single (face j (face i x))
    (S.go (face i x) 0 (start j) (S.go x 0 (start i) v))) ?_
  intro i j h
  rw [face_face x i j h,
    S.go_face x i 0 (start j) (by omega) ((start_le _).trans (by omega)),
    S.go_face x (j+1) 0 (start i) (by omega) ((start_le _).trans (by omega)),
    start_iff, start_iff, S.trans, S.trans, starts i j h]

theorem exacts_le (d : ℕ) : S.localExacts d ≤ (S.diff d).ker := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (S.diff_closed a)

theorem rel_le (A : X.Subcomplex) (m : ℕ) : S.rel A m ≤ S.localCycles A m := by
  cases m with
  | zero => exact le_top
  | succ n =>
    rw [localCycles]
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, v, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lsum_single]
      simp only [edge, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨face i x, A.map (skip n i).op hx, _, rfl⟩
    · rintro _ ⟨c, rfl⟩
      rw [Submodule.mem_comap, Finsupp.lsum_apply R _ c, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ (fun x _ => by rw [S.edge_closed]; exact zero_mem _)

end Transport

end
end CapVolume
