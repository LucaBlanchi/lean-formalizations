module

public import Proofs.PlaneLeft

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

structure Cut (a : K) where
  l : K →ₗ[F] F
  one : l 1 = 0
  alpha : l a = 1

namespace Cut

lemma exists_cut (ha : Full 2 a) : Nonempty (Cut a) := by
  have h : a ∉ Submodule.span F ({1} : Set K) := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    exact ha c (by rw [← hc,Algebra.smul_def,mul_one])
  obtain ⟨l,hl,e⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨l,e (Submodule.subset_span (by simp)),by revert hl; generalize l a = x; revert x; decide⟩

variable (C : Cut a)
lemma dual (d : D 2) (u : K) :
    C.l (lin a d * u) = d.toAdd.1*C.l u + d.toAdd.2*C.l (a*u) := by
  rw [lin,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,map_add,map_smul,map_smul]
  rfl

def P : Subgroup (H 2 a) where
  carrier := {x | C.l x.u = x.d.toAdd.2 ∧ C.l (a*x.u) = x.d.toAdd.1 ∧
                   C.l x.v = x.d.toAdd.1*x.d.toAdd.2}
  one_mem' := by
    change C.l 0 = 0 ∧ C.l (a*0) = 0 ∧ C.l 0 = (0 : F)*0
    simp
  mul_mem' := by
    rintro x y ⟨hx,hy,hz⟩ ⟨ha,hb,hc⟩
    change C.l (x.u+y.u) = x.d.toAdd.2+y.d.toAdd.2 ∧
      C.l (a*(x.u+y.u)) = x.d.toAdd.1+y.d.toAdd.1 ∧
      C.l (x.v+y.v+lin a x.d*y.u) =
        (x.d.toAdd.1+y.d.toAdd.1)*(x.d.toAdd.2+y.d.toAdd.2)
    simp only [map_add,mul_add,C.dual,hx,hy,hz,ha,hb,hc,true_and]
    ring
  inv_mem' := by
    rintro x ⟨hx,hy,hz⟩
    change C.l (-x.u) = -x.d.toAdd.2 ∧ C.l (a*(-x.u)) = -x.d.toAdd.1 ∧
      C.l (-x.v+lin a x.d*x.u) = (-x.d.toAdd.1)*(-x.d.toAdd.2)
    erw [map_neg,mul_neg,map_neg,map_add,map_neg,C.dual,hx,hy,hz]
    refine ⟨rfl,rfl,?_⟩
    generalize x.d.toAdd.1 = r
    generalize x.d.toAdd.2 = s
    revert r s
    decide

lemma mem (x : H 2 a) : x ∈ C.P ↔ C.l x.u = x.d.toAdd.2 ∧ C.l (a*x.u) = x.d.toAdd.1 ∧
    C.l x.v = x.d.toAdd.1*x.d.toAdd.2 := Iff.rfl

lemma z_mem (u : K) : z 2 a u ∈ C.P ↔ C.l u = 0 := by
  change (C.l 0 = 0 ∧ C.l (a*0) = 0 ∧ C.l u = (0 : F)*0) ↔ _
  simp

def lift (u : K) : C.P :=
  ⟨⟨u,(C.l (a*u)*C.l u) • a,Multiplicative.ofAdd (C.l (a*u),C.l u)⟩,
    rfl,rfl,show C.l ((C.l (a*u)*C.l u) • a) = C.l (a*u)*C.l u by
      rw [map_smul,C.alpha,smul_eq_mul,mul_one]⟩

def pack : C.P × F ≃ K × K where
  toFun x := (x.1.val.u,x.1.val.v + x.2 • a)
  invFun y :=
    let x := C.l (a*y.1)*C.l y.1
    let c := C.l y.2 - x
    (⟨⟨y.1,y.2-c • a,Multiplicative.ofAdd (C.l (a*y.1),C.l y.1)⟩,rfl,rfl,
      show C.l (y.2-c • a) = x by rw [map_sub,map_smul,C.alpha,smul_eq_mul,mul_one]; exact sub_sub_cancel _ _⟩,c)
  left_inv := by
    rintro ⟨⟨x,hx⟩,c⟩
    obtain ⟨hu,hw,hv⟩ := (C.mem x).mp hx
    dsimp only
    refine Prod.ext (Subtype.ext (H.ext rfl ?_ ?_)) ?_
    · dsimp only
      erw [map_add,map_smul,C.alpha,smul_eq_mul,mul_one,hv,hu,hw,add_sub_cancel_left,add_sub_cancel_right]
    · dsimp only
      rw [hu,hw]
      rfl
    · dsimp only
      erw [map_add,map_smul,C.alpha,smul_eq_mul,mul_one,hv,hu,hw,add_sub_cancel_left]
  right_inv y := Prod.ext rfl (sub_add_cancel _ _)

lemma order [Finite K] (h : Nat.card K = 2^n) (hn : 1 ≤ n) : Nat.card C.P = 2^(2*n-1) := by
  have he := Nat.card_congr C.pack
  rw [Nat.card_prod,Nat.card_prod,h,← pow_add,show Nat.card F = 2 from Nat.card_zmod 2] at he
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [he,← pow_succ,show 2*n-1+1 = n+n by omega]

end Cut
end TwoProfiles.Planes
