module

public import Proofs.Geo.Leibniz

@[expose] public section

open scoped Simplicial
open Finset CategoryTheory
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
  {m n d q : ℕ}

theorem face_face (x : X _⦋n+2⦌) (i j : ℕ) (h : i ≤ j) :
    face i (face (j+1) x) = face j (face i x) := by
  have he : skip n i ≫ skip (n+1) (j+1) = skip n j ≫ skip (n+1) i := by
    ext k
    let a := if k.val < i then k.val else k.val + 1
    let b := if k.val < j then k.val else k.val + 1
    change (if a < j+1 then a else a+1) = (if b < i then b else b+1)
    unfold a b
    split_ifs <;> omega
  unfold face
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, he]

theorem δ_closed (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
    (a : X _⦋n⦌ → V) : Closed R (δ R a) := by
  intro x
  let f := fun p : ℕ × ℕ => (-1:R)^p.1 • (-1:R)^p.2 • a (face p.2 (face p.1 x))
  have neg (i j : ℕ) (h : i ≤ j) : f (i,j) + f (j+1,i) = 0 := by
    unfold f
    dsimp only
    rw [face_face x i j h, pow_succ, mul_neg, mul_one, neg_smul,
      smul_comm ((-1:R)^j) ((-1:R)^i), add_neg_cancel]
  unfold δ
  simp only [smul_sum]
  rw [← sum_product (range (n+3)) (range (n+2)) f]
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

theorem lc_eval (g : X _⦋m⦌ → V) (c : Chains R X m) :
    Finsupp.linearCombination R g c = ∑ j : c.support, c j • g j.val := by
  rw [Finsupp.linearCombination_apply, Finset.univ_eq_attach]
  exact (Finset.sum_attach c.support (fun x => c x • g x)).symm

theorem mem_cycles (A : X.Subcomplex) (c : Chains R X m) :
    c ∈ cycles R A m ↔ RelativeCycle A c := by
  cases m with
  | zero => simp [cycles, RelativeCycle]
  | succ n => rw [cycles, Submodule.mem_comap, lc_eval, RelativeCycle]

theorem relations_le (R : Type v) [CommRing R] (A : X.Subcomplex) (m : ℕ) :
    relations R A m ≤ cycles R A m := by
  cases m with
  | zero => exact le_top
  | succ n =>
    rw [cycles]
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.linearCombination_single, one_smul]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨face i x, A.map (skip n i).op hx, rfl⟩
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have h := δ_closed R (fun y : X _⦋n⦌ => Finsupp.single y (1:R)) x
      simp only [boundary, map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
      exact h.symm ▸ zero_mem _

end
end CapVolume
