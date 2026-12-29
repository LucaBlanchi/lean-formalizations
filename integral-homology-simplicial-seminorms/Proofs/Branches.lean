module

public import Proofs.Corrected
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Monoid.CoprodI
open scoped Classical
noncomputable section

abbrev Multiple (ι E : Type) [Group E] := Monoid.CoprodI (fun _ : ι => E)
abbrev Double (E : Type) [Group E] := Monoid.CoprodI (fun _ : Bool => E)
abbrev Words (ι E : Type) [Group E] := Word (fun _ : ι => E)

variable {ι E : Type} [Group E] {i j : ι}

abbrev inc (i : ι) : E →* Multiple ι E := of (M := fun _ : ι => E) (i := i)

def proj (i : ι) (x : Multiple ι E) : E :=
  (Word.equivPair i (Word.equiv x)).head

theorem word_prod (w : Words ι E) : Word.equiv w.prod = w := Word.equiv.apply_symm_apply w

theorem prod_word (x : Multiple ι E) : (Word.equiv x).prod = x := Word.equiv.symm_apply_apply x

theorem inc_proj (i : ι) (a : E) (x : Multiple ι E) :
    proj i (inc i a * x) = a * proj i x := by
  have he : Word.equiv (inc i a * x) = inc i a • (Word.equiv x : Words ι E) := mul_smul (inc i a) x (Word.empty : Words ι E)
  unfold proj inc
  rw [he,Word.equivPair_smul_same]

theorem empty_proj (i : ι) : proj i (1 : Multiple ι E) = 1 := by
  unfold proj
  change (Word.equivPair i ((1:Multiple ι E) • (Word.empty : Words ι E))).head = 1
  rw [one_smul,Word.equivPair_eq_of_fstIdx_ne (by simp [Word.fstIdx,Word.empty])]

theorem proj_inc (i : ι) (a : E) : proj i (inc i a) = a := by
  simpa [empty_proj] using inc_proj i a 1

theorem foreign {w : Words ι E} (h : w.fstIdx ≠ some i) : proj i w.prod = 1 := by
  unfold proj
  rw [word_prod,Word.equivPair_eq_of_fstIdx_ne h]

theorem proj_other (h : i ≠ j) (a : E) : proj j (inc i a) = 1 := by
  by_cases ha : a = 1
  · rw [ha,map_one,empty_proj]
  have hh : (Word.empty : Words ι E).fstIdx ≠ some i := by simp [Word.empty,Word.fstIdx]
  let w : Words ι E := Word.cons (M := fun _ : ι => E) (i := i) a Word.empty hh ha
  have e : inc i a = w.prod :=
    calc
      _ = inc i a * (Word.empty : Words ι E).prod := by rw [Word.prod_empty,mul_one]
      _ = w.prod := (Word.prod_cons i a _ ha hh).symm
  rw [e]
  apply foreign
  intro he
  exact h (Option.some.inj ((Word.fstIdx_cons a _ hh ha).symm.trans he))

theorem strip (w : Words ι E) (i : ι) :
    ∃ r : Words ι E, r.fstIdx ≠ some i ∧ w.prod = inc i (proj i w.prod) * r.prod := by
  let p := Word.equivPair i w
  refine ⟨p.tail,p.fstIdx_ne,?_⟩
  unfold proj
  rw [word_prod]
  have e : Word.rcons p = w := (Word.equivPair i).symm_apply_apply _
  exact (congrArg Word.prod e.symm).trans (Word.prod_rcons p)

theorem proj_tail (u : Words ι E) (j : ι) (i : ι) (hu : u.fstIdx ≠ some i)
    (a : E) (ha : a ≠ 1) (v : Words ι E) (hv : v.fstIdx ≠ some i)
    (ne : u.prod ≠ 1 ∨ j ≠ i) :
    proj j (u.prod⁻¹ * (inc i a * v.prod)) = proj j u.prod⁻¹ := by
  induction u using Word.consRecOn generalizing i a v with
  | empty =>
    have hji : j ≠ i := ne.resolve_left (by simp)
    rw [Word.prod_empty,inv_one,one_mul,empty_proj]
    rw [show inc i a * v.prod = (Word.cons (M := fun _ : ι => E) (i:=i) a v hv ha).prod from
      (Word.prod_cons (M := fun _ : ι => E) i a v ha hv).symm]
    exact foreign (by simp [Ne.symm hji])
  | cons k b w h₁ h₂ ih =>
    have hk : k ≠ i := by simpa using hu
    let r : Words ι E := Word.cons (M := fun _ : ι => E) (i:=i) a v hv ha
    have hr : r.fstIdx ≠ some k := by simp [r,Ne.symm hk]
    have er : inc i a * v.prod = r.prod := (Word.prod_cons (M := fun _ : ι => E) i a v ha hv).symm
    rw [er,Word.prod_cons,mul_inv_rev,← map_inv,mul_assoc]
    by_cases hw : w.prod ≠ 1 ∨ j ≠ k
    · have hL := ih k h₁ b⁻¹ (inv_ne_one.mpr h₂) r hr hw
      have hR := ih k h₁ b⁻¹ (inv_ne_one.mpr h₂) Word.empty (by simp [Word.empty,Word.fstIdx]) hw
      rw [Word.prod_empty,mul_one] at hR
      exact hL.trans hR.symm
    push Not at hw
    obtain ⟨hw,rfl⟩ := hw
    rw [hw,inv_one,one_mul,one_mul]
    exact (inc_proj _ _ _).trans (by rw [foreign hr,mul_one,proj_inc])

end
end ZeroSeminorm.Diagonal
