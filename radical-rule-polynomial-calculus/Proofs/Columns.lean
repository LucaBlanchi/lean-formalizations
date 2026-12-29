module
public import Proofs.Blocks
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J

def step (v : Vec (J × T) K) (I : Finset (J × T)) := ∑ j : J, v (I ∪ row T j)

theorem step_add (v w : Vec (J × T) K) (I) : step (v+w) I = step v I + step w I := by
  simp [step,sum_add_distrib]

def attainable (K J T : Type) [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
    (k : ℕ) : Submodule K (Vec (J × T) K) where
  carrier := {rhs | ∃ v : Vec (J × T) K,
    (∀ I, I.card ≠ k+(Fintype.card T) → v I = 0) ∧ (∀ I, I.card = k → step v I = rhs I)}
  zero_mem' := ⟨0,fun _ _ => rfl,by simp [step]⟩
  add_mem' := by
    rintro a b ⟨v,hv,sv⟩ ⟨w,hw,sw⟩
    exact ⟨v+w,fun I hi => by simp [hv _ hi,hw _ hi],fun I hi => by simp [step_add,sv _ hi,sw _ hi]⟩
  smul_mem' := by
    rintro c a ⟨v,hv,sv⟩
    exact ⟨c • v,fun I hi => by simp [hv _ hi],fun I hi => by
      rw [Pi.smul_apply,← sv _ hi]; simp [step,mul_sum]⟩

theorem col {B : Finset (J × T)} {k : ℕ} (size : B.card = k+t) :
    (∑ j ∈ full B, Pi.single (B \ row T j) (1 : K)) ∈ attainable K J T k := by
  refine ⟨Pi.single B 1,fun I hi => by simp [show I ≠ B from fun e => hi (e ▸ size)],?_⟩
  intro I hi
  rw [sum_apply,full,sum_filter,step]
  apply sum_congr rfl
  intro j _
  simp only [Pi.single_apply]
  by_cases h : I ∪ row T j = B
  · subst B
    have d := card_union_eq_card_add_card.mp (show (I ∪ row T j).card = I.card + (row T j).card by
      rw [hi,row_card,size])
    simp [subset_union_right,union_sdiff_cancel_right d]
  · rw [ite_eq_right h]
    split
    · rename_i sub
      have ne : I ≠ B \ row T j := fun e => h (e ▸ sdiff_union_of_subset sub)
      rw [ite_eq_right ne]
    · rfl

theorem solve_layer {D k : ℕ} (ht : 0 < t) (hd : k+t ≤ D)
    (len : Long D t L) (safe : Safe K (D/t)) (rhs : Vec (J × T) K) :
    ∃ v : Vec (J × T) K, (∀ I, I.card ≠ k+t → v I = 0) ∧ (∀ I, I.card = k → step v I = rhs I) := by
  change rhs ∈ attainable K J T k
  by_contra hn
  obtain ⟨l,hl,kill⟩ := Submodule.exists_le_ker_of_notMem hn
  let c (I : Finset (J × T)) := l (Pi.single I 1)
  have he (B : Finset (J × T)) (hb : B.card = k+t) :
      ∑ j ∈ full B, c (B \ row T j) = 0 := by
    unfold c
    rw [← map_sum]
    exact kill (col hb)
  have all (I : Finset (J × T)) : c I = 0 := by
    by_cases hi : I.card = k
    · exact row_injective c ht hd len safe he I hi
    apply kill
    refine ⟨0,fun _ _ => rfl,fun S hS => ?_⟩
    simp [step,show S ≠ I from fun e => hi (e ▸ hS)]
  apply hl
  rw [← univ_sum_single rhs]
  rw [map_sum]
  apply sum_eq_zero
  intro I _
  have e : (Pi.single I (rhs I) : Vec (J × T) K) = rhs I • Pi.single I (1 : K) := by
    ext x; simp [Pi.single_apply]
  rw [e,map_smul,show l (Pi.single I 1) = 0 from all I,smul_zero]

end RadicalPC
