module
public import Proofs.Shift.Orbit

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def gen (b : Bool) (k : ℤ) := lift (fun z : Bool => if z = b then of z else of z * (of b)^k)
lemma undo (b : Bool) (k : ℤ) (x : P) : gen b (-k) (gen b k x) = x := by
  have he : (gen b (-k)).comp (gen b k) = MonoidHom.id P := by
    ext z : 1
    simp [gen]
    cases z <;> cases b <;> simp
  exact DFunLike.congr_fun he x

def genAut (b : Bool) : MulAut P :=
  ⟨⟨gen b 3,gen b (-3),undo b 3,fun w => by simpa using undo b (-3) w⟩,map_mul (gen b 3)⟩

lemma on_basis (b : Bool) : genAut b a = a := by
  change gen b 3 a = _
  cases b <;> simp [gen,a,X,Y,commutatorElement_def] <;> group

lemma on_coordinate (b : Bool) (w : P) : index (genAut b w) = act (of b) (index w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, (index_zero 1).mpr D₁.one_mem,map_zero]
  | of c =>
    change index (gen b 3 (of c)) = _
    have h₀ : index (of false) = e₁ := by change index X = _;simp [index,e₁]
    have h₁ : index (of true) = e₂ := by change index Y = _;simp [index,e₂]
    cases b <;> cases c <;> simp [act_of,gen,up,low,idx_mul,h₀,h₁,
      index_pow,e₁,e₂]
  | inv_of c h => rw [map_inv,idx_inv,idx_inv,h,map_neg]
  | mul u v h k => rw [map_mul,idx_mul,idx_mul,h,k,map_add]

lemma nielsen (x : P) : ∃ T : MulAut P, T a = a ∧ ∀ w, index (T w) = act x (index w) := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨1,rfl,fun _ => (act_one _).symm⟩
  | of b => exact ⟨_,on_basis b,on_coordinate b⟩
  | inv_of b h =>
    obtain ⟨T,ht,hT⟩ := h
    refine ⟨T⁻¹,by rw [MulAut.inv_apply,MulEquiv.symm_apply_eq]; exact ht.symm,fun w => ?_⟩
    have H := hT (T⁻¹ w)
    rw [MulAut.apply_inv_self] at H
    exact (by have := congrArg (act (of b)⁻¹) H; rwa [act_back,eq_comm] at this)
  | mul x y h k =>
    obtain ⟨T,ht,hT⟩ := h
    obtain ⟨R,hr,hR⟩ := k
    exact ⟨T*R,by rw [MulAut.mul_apply,hr,ht],fun w => by rw [MulAut.mul_apply,hT,hR,act_mul]⟩

end FiniteResidual.Shift
