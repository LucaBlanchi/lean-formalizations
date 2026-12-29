module

public import Proofs.FockVector

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

abbrev Two (V : Type*) := V → V → ℝ
def skew (A : Two V) := ∀ i j, A i j = -A j i
def energy (A : Two V) := (∑ i, ∑ j, A i j * A i j) / 2

def C (A : Two V) : Form V (n+2) →ₗ[ℝ] Form V n :=
  (1/2:ℝ) • ∑ i, (J (A i)).comp (I i)

theorem C_apply (A : Two V) (F : Form V (n+2)) :
    C A F = (1/2:ℝ) • ∑ i, J (A i) (I i F) := by
  simp [C,LinearMap.sum_apply]

theorem alternating.C {F : Form V (n+2)} (h : alternating F) (A : Two V) :
    alternating (C A F) := by
  rw [C_apply]
  exact (alternating.sum fun i _ => (h.contract i).J _).smul _

variable [DecidableEq V]
def L (A : Two V) : Form V n →ₗ[ℝ] Form V (n+2) :=
  (1/2:ℝ) • ∑ i, (E (unit i)).comp (E (A i))

theorem L_apply (A : Two V) (F : Form V n) :
    L A F = (1/2:ℝ) • ∑ i, E (unit i) (E (A i) F) := by
  simp [L,LinearMap.sum_apply]

theorem alternating.L {F : Form V n} (h : alternating F) (A : Two V) :
    alternating (L A F) := by
  rw [L_apply]
  exact (alternating.sum fun _ _ => (h.create _).create _).smul _

theorem dual {F : Form V n} {G : Form V (n+2)} (hf : alternating F) (hg : alternating G)
    (A : Two V) : dot (L A F) G = dot F (C A G) := by
  rw [L_apply,C_apply,dot_smul,dot_smul',dot_sum,dot_sum']
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [adjoint (hf.create _) hg]
  simp [unit]; exact adj hf (hg.contract _) _

variable {A : Two V}
theorem cancel_twice (hA : skew A) (t : V) (F : Form V n) :
    ∑ i, E (unit i) (A i t • F) = -E (A t) F := by
  simp_rw [hA _ t,neg_smul,map_neg,sum_neg_distrib]
  exact congrArg Neg.neg (sum_un _ _)

theorem commute (hA : skew A) (t : V) (F : Form V (n+1)) :
    I t (L A F) = E (A t) F + L A (I t F) := by
  rw [L_apply,L_apply,map_smul,map_sum]
  simp_rw [car t (unit _) (E _ F),car t (A _) F,map_sub,sum_sub_distrib]
  rw [cancel_twice hA]
  have B : ∑ i, unit i t • E (A i) F = E (A t) F := by simp [unit,ite_smul]
  rw [B]
  module

theorem commute0 (hA : skew A) (t : V) (F : Form V 0) : I t (L A F) = E (A t) F := by
  rw [L_apply,map_smul,map_sum]
  simp_rw [car t (unit _) (E _ F),vacuum t (A _) F,sum_sub_distrib]
  rw [cancel_twice hA]
  have B : ∑ i, unit i t • E (A i) F = E (A t) F := by simp [unit,ite_smul]
  rw [B]
  module

end
end ProductVolume.Fock
