module

public import Matrices.LocalOrderDensity
public import Matrices.LocalOrderSaturation

@[expose] public section

namespace Matrices.LocalOrder.Completion
noncomputable section

open Finset Module
variable {p a d k : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B]
    [Algebra ℤ_[p] B] (D : Completion p d O B) (P : PowerOrder O k)

def IsLattice (H : Submodule ℤ_[p] (Fin a → B)) : Prop :=
  (∀ x ∈ H,D.f P.θ • x ∈ H) ∧ Submodule.span B (H : Set (Fin a → B)) = ⊤

theorem order_smul {H : Submodule ℤ_[p] (Fin a → B)} (h : D.IsLattice P H)
    {x : Fin a → B} (hx : x ∈ H) (r : P.R) : D.f r.val • x ∈ H := by
  have hh (n : ℕ) : D.f P.θ ^ n • x ∈ H := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',mul_smul]; exact h.1 _ ih
  rw [← P.basis.sum_repr r,Submodule.coe_sum,map_sum,Finset.sum_smul]
  apply H.sum_mem
  intro i _
  rw [Submodule.coe_smul_of_tower,map_zsmul,smul_assoc,P.power,map_pow]
  exact H.toAddSubgroup.zsmul_mem (hh _) _

theorem conductor {H : Submodule ℤ_[p] (Fin a → B)} (h : D.IsLattice P H)
    (x : Fin a → B) : P.R.toAddSubgroup.index • x ∈ H := by
  have ht : x ∈ Submodule.span B (H : Set (Fin a → B)) := h.2.symm ▸ Submodule.mem_top
  suffices ∀ z : B,(P.R.toAddSubgroup.index • z) • x ∈ H by
    simpa only [smul_assoc,one_smul] using this 1
  induction ht using Submodule.span_induction with
  | mem y hy =>
    intro z
    rw [← D.c.sum_repr z,Finset.smul_sum,Finset.sum_smul]
    apply H.sum_mem
    intro i _
    have hu := D.order_smul P h hy
      ⟨_,P.R.toAddSubgroup.nsmul_index_mem (D.b i)⟩
    change D.f (P.R.toAddSubgroup.index • D.b i) • y ∈ H at hu
    rw [map_nsmul,D.eq] at hu
    rw [smul_comm,smul_assoc]
    exact H.smul_mem _ hu
  | zero => intro z; simp
  | add y z _ _ hy hz => intro t; rw [smul_add]; exact H.add_mem (hy t) (hz t)
  | smul r y _ hy =>
    intro t
    rw [← mul_smul,smul_mul_assoc]
    exact hy _

theorem contains_power {H : Submodule ℤ_[p] (Fin a → B)} (h : D.IsLattice P H) :
    ∃ s : ℕ,∀ x : Fin a → B,(p^s:ℕ) • x ∈ H := by
  obtain ⟨s,z,hz,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd P.full p
    (Fact.out : p.Prime).ne_one
  have hu : IsUnit (z:ℤ_[p]) := by
    by_contra ht
    rw [PadicInt.not_isUnit_iff,← PadicInt.mem_nonunits,← IsLocalRing.mem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker,
      map_natCast,ZMod.natCast_eq_zero_iff] at ht
    exact hz ht
  obtain ⟨u,hu⟩ := hu
  refine ⟨s,fun x => ?_⟩
  have hr := D.conductor P h x
  rw [he,mul_comm,mul_smul,← Nat.cast_smul_eq_nsmul ℤ_[p],← hu] at hr
  simpa only [smul_smul,Units.inv_mul,one_smul] using H.smul_mem ((u⁻¹).val) hr

end
end Matrices.LocalOrder.Completion
