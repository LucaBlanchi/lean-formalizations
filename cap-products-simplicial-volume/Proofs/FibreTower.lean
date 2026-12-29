module

public import Proofs.FibrePower
public import Proofs.CupPower

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem volume_unit (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : X.Subcomplex) (N-d))
    (p : cocycles K X d) (hd : d=0) (h1 : ∀ x, p.val x = 1)
    (hβ : cap ⊥ (representative ⊥ α) d p = β.val) :
    volume ⊥ β = volume ⊥ α := by
  subst d
  let c := representative ⊥ α
  have he : β = α := by
    refine Subtype.ext (hβ.symm.trans (Eq.trans ?_ (represents ⊥ α).2))
    have hb (x : X _⦋N⦌) : back N x = x := by
      unfold back
      rw [Nat.sub_self]
      exact Projective.front_id x
    change ∑ j : c.support, (c j * p.val (front 0 j.val)) • classOf K ⊥ (back N j.val) =
      (relations K ⊥ N).mkQ c
    simp only [hb,h1,mul_one,classOf,← map_smul,← map_sum,Finsupp.smul_single, mul_one, smul_eq_mul]
    congr 1
    exact (sum_attach c.support fun x => Finsupp.single x (c x)).trans (Finsupp.sum_single c)
  rw [he]

theorem make (a : cocycles K X D) (α : homology K (⊥ : X.Subcomplex) N)
    (h : s*D ≤ N) (hd : 0 < D) (he : D%2=0) :
    ∃ T : Tower X K N D s, volume ⊥ (T.C 0) = volume ⊥ α ∧
      ∀ j ≤ s, cap ⊥ (representative ⊥ α) (j*D) (pow a j) = (T.C j).val := by
  let c := representative ⊥ α
  let C (j : ℕ) : homology K (⊥ : X.Subcomplex) (N-j*D) :=
    if hj : j*D ≤ N then ⟨_,cap_is_cycle ⊥ c (represents ⊥ α).1 _ hj (pow a j)⟩ else 0
  have eq (j : ℕ) (hj : j ≤ s) : cap ⊥ c (j*D) (pow a j) = (C j).val := by
    rw [show C j = _ from dite_eq_left ((Nat.mul_le_mul_right D hj).trans h)]
  have step (j : ℕ) (hj : j < s) :
      evalCap ⊥ (representative ⊥ (C j)) a (N-(j+1)*D) = (C (j+1)).val := by
    have hl := (Nat.mul_le_mul_right D hj).trans h
    have ha := power_cap a c a j (C j) (eq j hj.le) (Nat.succ_mul j D).symm
      (Nat.add_sub_of_le hl)
    rw [← ha, ← eq (j+1) hj]
    congr 1
    exact Subtype.ext (funext fun x => (blocks_succ a j x (Nat.succ_mul j D).symm).symm)
  exact ⟨⟨h,hd,he,a,C,step⟩, volume_unit α (C 0) (pow a 0) (Nat.zero_mul _) (by simp [pow,blocks])
    (eq 0 (Nat.zero_le _)), eq⟩

end Tower

end
end CapVolume
