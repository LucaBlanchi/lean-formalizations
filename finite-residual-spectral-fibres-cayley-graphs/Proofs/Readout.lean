module
public import Proofs.Flow
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
open Area Filter

def current (w : P) (v : Plane) : ℤ := by
  classical
  exact if h : w ∈ D₁ then (ledger h).choose v - (ledger h).choose (v-(0,1)) else 0

theorem stabilizes {w : P} (hw : w ∈ D₁) (v : Plane) :
    ∀ᶠ n in atTop, readA w n v = current w v := by
  simp only [current,dite_eq_left hw]
  exact (ledger hw).choose_spec.2 v

theorem current_support {w : P} (hw : w ∈ D₁) :
    (Function.support (current w)).Finite := by
  let c := (ledger hw).choose
  apply (c.support.finite_toSet.union (c.support.finite_toSet.image (fun v => v+(0,1)))).subset
  intro v hv
  change current w v ≠ 0 at hv
  rw [current,dite_eq_left hw] at hv
  by_cases h : c v = 0
  · right
    refine ⟨v-(0,1),Finsupp.mem_support_iff.mpr (fun e => hv ?_),sub_add_cancel ..⟩
    change c v - c (v-(0,1)) = 0
    rw [h,e,sub_zero]
  exact .inl (Finsupp.mem_support_iff.mpr h)

theorem one_of_quiet {w : P} (hw : w ∈ D₁) (h : current w = 0) : w ∈ D₂ := by
  let c := (ledger hw).choose
  have hc : c = 0 := by
    by_contra hn
    obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image c.support Prod.snd
      (Finsupp.support_nonempty_iff.mpr hn)
    have hq := congrFun h v
    rw [current,dite_eq_left hw] at hq
    have e : c v = c (v-(0,1)) := sub_eq_zero.mp hq
    have ht := hmin (v-(0,1)) (Finsupp.mem_support_iff.mpr (e ▸ Finsupp.mem_support_iff.mp hv))
    simp at ht
  have he : output c = dmap w := (ledger hw).choose_spec.1
  rw [hc,output_zero] at he
  exact (QuotientGroup.eq_one_iff _).mp he.symm

theorem current_mul {w z : P} (hw : w ∈ D₁) (hz : z ∈ D₁) :
    current (w*z) = current w + current z := by
  funext v
  obtain ⟨n,h1,h2,h3⟩ :=
    ((stabilizes (D₁.mul_mem hw hz) v).and ((stabilizes hw v).and (stabilizes hz v))).exists
  rw [←h1,Pi.add_apply,←h2,←h3,readA_mul hw]

theorem current_inv {w : P} (hw : w ∈ D₁) : current w⁻¹ = -current w := by
  funext v
  obtain ⟨n,h1,h2⟩ := ((stabilizes (D₁.inv_mem hw) v).and (stabilizes hw v)).exists
  rw [←h1,Pi.neg_apply,←h2,read_neg hw]

theorem current_cj {w : P} (hw : w ∈ D₁) (z : P) (v : Plane) :
    current (cj z w) v = current w (v-index z) := by
  have hu : cj z w ∈ D₁ := (derivedSeries_normal P 1).conj_mem _ hw _
  obtain ⟨n,h1,h2⟩ := ((stabilizes hu v).and (stabilizes hw (v-index z))).exists
  rw [←h1,←h2,readA,readA,cj,map_mul,map_mul,map_inv,
    (conjugate (h:=eval (0:Grid n) z) (first _ _ hw) _).1,coords]
  simp [index,project,bar]

theorem quiet {w : P} (hw : w ∈ D₂) : current w = 0 := by
  funext v
  have h : w ∈ D₁ := derivedSeries_antitone P (by decide : 1 ≤ 2) hw
  obtain ⟨n,e⟩ := (stabilizes h v).exists
  rw [←e,readA,second _ w hw]
  rfl

end FiniteResidual
