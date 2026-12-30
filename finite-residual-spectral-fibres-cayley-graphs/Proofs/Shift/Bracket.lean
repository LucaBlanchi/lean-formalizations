module
public import Proofs.Shift.Line

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable (f : Colour) {x y z : P}
lemma cj_one (t : P) : cj t 1 = 1 := by simp [cj]
lemma cj_inv (t w : P) : cj t w⁻¹ = (cj t w)⁻¹ := by simp [cj,mul_assoc]
lemma cj_mul (t v w : P) : cj t (v*w) = cj t v * cj t w := by unfold cj;group
lemma idx_mul (v w : P) : index (v*w) = index v + index w := by simp [index,Prod.mk_add_mk]
lemma idx_inv (w : P) : index w⁻¹ = -index w := by
  rw [← zpow_neg_one];simp [index,Prod.neg_mk]
lemma inside (t : P) (h : x ∈ D₁) : cj t x ∈ D₁ := (derivedSeries_normal P 1).conj_mem _ h t
lemma bracket (hx : x ∈ D₁) (hy : y ∈ D₁) : ⁅x,y⁆ ∈ D₂ :=
  Subgroup.commutator_mem_commutator hx hy

lemma br_symm (hx : x ∈ D₁) (hy : y ∈ D₁) : count f ⁅x,y⁆ = -count f ⁅y,x⁆ := by
  rw [← count_inv _ (bracket hy hx),commutatorElement_inv]

lemma br_left (hx : x ∈ D₁) (hy : y ∈ D₁) (hz : z ∈ D₁) :
    count f ⁅x*y,z⁆ = count f ⁅x,z⁆ + count f ⁅y,z⁆ := by
  have he : ⁅x*y,z⁆ = cj x ⁅y,z⁆ * ⁅x,z⁆ := by simp only [cj,commutatorElement_def]; group
  have hh : cj x ⁅y,z⁆ ∈ D₂ := (derivedSeries_normal P 2).conj_mem _ (bracket hy hz) _
  rw [he,count_mul f hh (bracket hx hz),count_cj f (bracket hy hz),add_comm]

lemma br_right (hx : x ∈ D₁) (hy : y ∈ D₁) (hz : z ∈ D₁) :
    count f ⁅x,y*z⁆ = count f ⁅x,y⁆ + count f ⁅x,z⁆ := by
  rw [br_symm f hx (D₁.mul_mem hy hz),br_left f hy hz hx,br_symm f hx hy,br_symm f hx hz]
  ring

lemma br_inv (hx : x ∈ D₁) (hy : y ∈ D₁) : count f ⁅x⁻¹,y⁆ = -count f ⁅x,y⁆ := by
  have h := br_left f (D₁.inv_mem hx) hx hy
  rw [inv_mul_cancel,show ⁅(1:P),y⁆ = 1 by simp [commutatorElement_def],count_one] at h;omega
lemma br_inv' (hx : x ∈ D₁) (hy : y ∈ D₁) : count f ⁅x,y⁻¹⁆ = -count f ⁅x,y⁆ := by
  rw [br_symm f hx (D₁.inv_mem hy),br_inv f hy hx,br_symm f hx hy]

lemma br_std (v w : P) : count f ⁅cj v a,cj w a⁆ = sign f (index w - index v) := by
  have he : ⁅cj v a,cj w a⁆ = cj v (test (v⁻¹*w)) := by
    simp only [cj,test,commutatorElement_def];group
  rw [he,count_cj f (test_mem _),count_test,idx_mul,idx_inv,sub_eq_neg_add]

lemma genD {R : P → Prop} (hx : x ∈ D₁) (h : ∀ v, R (cj v a)) (o : R 1)
    (m : ∀ v w, v ∈ D₁ → w ∈ D₁ → R v → R w → R (v*w))
    (i : ∀ v, v ∈ D₁ → R v → R v⁻¹) : R x := by
  rw [gen_one] at hx
  induction hx using Subgroup.closure_induction with
  | one => exact o
  | mem w hw =>
    obtain ⟨z,t,hv,rfl⟩ := hw
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact h _
  | mul v w hv hw ih ik => exact m v w (gen_one.symm ▸ hv) (gen_one.symm ▸ hw) ih ik
  | inv v hv ih => exact i v (gen_one.symm ▸ hv) ih

end FiniteResidual.Shift
