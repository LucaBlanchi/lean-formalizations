module

public import Proofs.Coinduce
public import Proofs.Rigid

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

namespace Orbit
variable (P : Subgroup Q)

def idx (q : Q) : Q ⧸ P := QuotientGroup.mk q⁻¹
def rep (i : Q ⧸ P) : Q := if i = idx P 1 then 1 else i.out⁻¹

@[simp] lemma idx_rep (i : Q ⧸ P) : idx P (rep P i) = i := by
  unfold rep
  split
  · exact Eq.symm ‹_›
  · rw [idx,inv_inv]
    exact Quotient.out_eq i

@[simp] lemma rep_one : rep P (idx P 1) = 1 := by simp [rep]

lemma idx_iff (x y : Q) : idx P x = idx P y ↔ x*y⁻¹ ∈ P := by
  rw [idx,idx,QuotientGroup.eq,inv_inv]

@[simp] lemma idx_mul (p : P) (x : Q) : idx P (p.val*x) = idx P x := by
  rw [idx_iff,mul_inv_cancel_right]
  exact p.2

def res (x : Q) : P :=
  ⟨x * (rep P (idx P x))⁻¹,(idx_iff P _ _).mp (idx_rep _ _).symm⟩

@[simp] lemma res_rep (i : Q ⧸ P) : res P (rep P i) = 1 := by
  ext
  simp [res]

@[simp] lemma res_mul (p : P) (x : Q) : res P (p.val*x) = p * res P x := by
  ext
  simp [res,mul_assoc]

@[simp] lemma res_one : res P 1 = 1 := by
  ext
  simp [res]

@[simp] lemma idx_val (p : P) : idx P p.val = idx P 1 := by
  simpa using idx_mul P p 1

@[simp] lemma res_val (p : P) : res P p.val = p := by
  simpa using res_mul P p 1

@[simp] lemma rebuild (x : Q) : (res P x).val * rep P (idx P x) = x := by
  simp [res]

variable (A : Act P)

def coEquiv : coSpace P A ≃ ((Q ⧸ P) → A) where
  toFun x i := x.val (rep P i)
  invFun u := ⟨fun x => A.ρ (res P x) (u (idx P x)),fun p x => by
    dsimp only
    rw [res_mul,idx_mul,A.mul_apply]⟩
  left_inv x := Subtype.ext (funext fun q => (x.2 (res P q) _).symm.trans
    (congrArg x.val (rebuild P q)))
  right_inv u := funext fun i => by simp

lemma coCard [Finite Q] : Nat.card (coinduce P A) = Nat.card A ^ P.index := by
  change Nat.card (coSpace P A) = _
  rw [Nat.card_congr (coEquiv P A),Nat.card_fun,Subgroup.index]

end Orbit

end TwoProfiles.Tests.Act
