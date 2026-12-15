module

public import Matrices.LocalOrderImage

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

/-- k is one less than the rank, so the top coordinate has index k. -/
structure PowerOrder (O : Type) [CommRing O] (k : ℕ) where
  θ : O
  R : Submodule ℤ O
  basis : Basis (Fin (k+1)) ℤ R
  power : ∀ i,(basis i).val = θ^i.val
  mul : ∀ x ∈ R,θ*x ∈ R
  full : R.toAddSubgroup.index ≠ 0

variable {a k : ℕ} {O : Type} [CommRing O]

namespace PowerOrder

variable (P : PowerOrder O k)

def act : Module.End ℤ (Fin a → P.R) :=
  { toFun := fun x j => ⟨P.θ * (x j).val,P.mul _ (x j).property⟩
    map_add' := fun x y => by ext; simp [mul_add]
    map_smul' := fun z x => by ext; simp [mul_left_comm] }

theorem act_step (i : Fin a) (j : Fin k) :
    P.act (vectorBasis P.basis (i,j.castSucc)) = vectorBasis P.basis (i,j.succ) := by
  rw [vectorBasis_apply,vectorBasis_apply]
  ext l
  change P.θ * ((Pi.single i (P.basis j.castSucc) : Fin a → P.R) l).val = ((Pi.single i (P.basis j.succ) : Fin a → P.R) l).val
  by_cases h : l = i
  · subst l; simp [P.power,pow_succ']
  · simp [h]

theorem act_intertwines (g : Fin a → Fin a → O) (x : Fin a → P.R) :
    orderMap P.R g (P.act x) = scalarEntry P.θ (orderMap P.R g x) := by
  change ∑ j,(P.θ * (x j).val) • g j = P.θ • ∑ j,(x j).val • g j
  simp only [mul_smul,Finset.smul_sum]

theorem smul_mem (H : Submodule ℤ (Fin a → O)) (h : ∀ x ∈ H,P.θ • x ∈ H)
    {x : Fin a → O} (hx : x ∈ H) (r : P.R) : r.val • x ∈ H := by
  have hh (n : ℕ) : P.θ^n • x ∈ H := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',mul_smul]; exact h _ ih
  rw [← P.basis.sum_repr r,Submodule.coe_sum,Finset.sum_smul]
  apply H.sum_mem
  intro i _
  rw [Submodule.coe_smul_of_tower,smul_assoc,P.power]
  exact H.smul_mem _ (hh _)

theorem orderMap_le (H : Submodule ℤ (Fin a → O)) (h : ∀ x ∈ H,P.θ • x ∈ H)
    (g : Fin a → Fin a → O) (hg : ∀ i,g i ∈ H) : (orderMap P.R g).range ≤ H := by
  rintro _ ⟨x,rfl⟩
  change (∑ i,(x i).val • g i) ∈ H
  exact H.sum_mem (fun i _ => P.smul_mem H h (hg i) (x i))

end PowerOrder
end
end Matrices.LocalOrder
