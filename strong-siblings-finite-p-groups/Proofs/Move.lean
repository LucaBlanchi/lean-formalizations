module
public import Proofs.Frat
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}


def changeLift (D : Data p K) (d e : K) : D.G d ≃ D.G e := coord.trans coord.symm

@[simp] theorem cl_v (x : D.G d) : (changeLift D d e x).v = x.v := rfl
@[simp] theorem cl_z (x : D.G d) : (changeLift D d e x).z = x.z := rfl
@[simp] theorem cl_π (x : D.G d) : (changeLift D d e x).π = x.π := rfl
@[simp] theorem cl_cen (z : Z p) : changeLift D d e (cen D d z) = cen D e z := rfl

def move (D : Data p K) (d e : K) (S : EndK p K) (t : K × K → Z p) :
    D.G d ≃ D.G e where
  toFun x := ⟨shear S x.v,x.z+t x.π⟩
  invFun x := ⟨x.v-small p (S x.π),x.z-t x.π⟩
  left_inv x := by ext1 <;> simp [π,shear]
  right_inv x := by ext1 <;> simp [π,shear]

variable (S : EndK p K) (t : K × K → Z p)
@[simp] theorem mv_v (x : D.G d) : (move D d e S t x).v = shear S x.v := rfl
@[simp] theorem mv_z (x : D.G d) : (move D d e S t x).z = x.z + t x.π := rfl
@[simp] theorem mv_π (x : D.G d) : (move D d e S t x).π = x.π := bar_shear S x.v

theorem mv_P (ht : t 0 = 0) {x : D.G d} (hx : x.π = 0) :
    move D d e S t x = changeLift D d e x := by
  ext1 <;> simp [hx,ht,shear,show bar p x.v = 0 from hx]

theorem mv_mul (x y : D.G d)
    (ht : t (x.π+y.π) = t x.π+t y.π+D.err d e S x.π y.π) :
    move D d e S t (x*y) = move D d e S t x * move D d e S t y := by
  ext1
  · simp [shear_add]
  · simp only [mv_z,mul_z,π_mul,ht,mv_v,D.shear_c d e]; unfold π; abel

theorem mv_err (x y : D.G d) :
    move D d e S 0 x * move D d e S 0 y =
    move D d e S 0 (x*y) * cen D e (D.err d e S x.π y.π) := by
  ext1
  · simp [shear_add]
  · simp [D.shear_c d e,π,add_assoc]

theorem err_id (x y : D.G d) :
    changeLift D d e x * changeLift D d e y =
    changeLift D d e (x*y) * cen D e (D.err d e 0 x.π y.π) := by
  have H (z : D.G d) : move D d e 0 0 z = changeLift D d e z := by ext1 <;> simp [shear]
  simpa only [H] using mv_err (e := e) 0 x y

theorem cl_mul (x y : D.G d) (h : x.π = 0 ∨ y.π = 0) :
    changeLift D d e (x*y) = changeLift D d e x * changeLift D d e y := by
  rw [err_id]
  have he : D.err d e 0 x.π y.π = 0 := by
    rcases h with h | h <;> simp [err,h] <;> exact map_zero _
  rw [he,cen_zero,mul_one]

theorem cl_comm {x : D.G d} (h : x.π = 0) (y : D.G d) :
    D.b d x.v y.v = D.b e x.v y.v := by
  obtain ⟨v,hv⟩ := ker_bar h
  rw [hv,b_small,b_small]

theorem cl_conj {x : D.G d} (h : x.π = 0) (y : D.G d) :
    changeLift D d e (y*x*y⁻¹) =
      changeLift D d e y * changeLift D d e x * (changeLift D d e y)⁻¹ := by
  rw [conj,conj,cl_mul _ _ (Or.inr h),cl_cen,cl_v,cl_v]
  obtain ⟨v,hv⟩ := ker_bar h
  rw [hv,small_b,small_b]

