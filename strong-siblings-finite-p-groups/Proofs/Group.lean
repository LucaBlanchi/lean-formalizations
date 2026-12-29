module
public import Proofs.Delta
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.QuotientGroup.Basic
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)

@[ext] structure G (D : Data p K) (d : K) where
  v : V p K
  z : Z p
variable {D} {d e : K}
namespace G
instance : One (D.G d) := ⟨⟨0,0⟩⟩
instance : Mul (D.G d) := ⟨fun x y => ⟨x.v + y.v,x.z+y.z+D.c d x.v y.v⟩⟩
instance : Inv (D.G d) := ⟨fun x => ⟨-x.v,-x.z-D.c d (-x.v) x.v⟩⟩
@[simp] theorem one_v : (1 : D.G d).v = 0 := rfl
@[simp] theorem one_z : (1 : D.G d).z = 0 := rfl
@[simp] theorem mul_v (x y : D.G d) : (x*y).v = x.v+y.v := rfl
@[simp] theorem mul_z (x y : D.G d) : (x*y).z = x.z+y.z+D.c d x.v y.v := rfl
@[simp] theorem inv_v (x : D.G d) : (x⁻¹).v = -x.v := rfl
@[simp] theorem inv_z (x : D.G d) : (x⁻¹).z = -x.z-D.c d (-x.v) x.v := rfl

instance : Group (D.G d) where
  mul_assoc x y z := by ext1 <;> simp [c_add,add_c] <;> abel
  one_mul x := by ext1 <;> simp
  mul_one x := by ext1 <;> simp
  inv_mul_cancel x := by ext1 <;> simp; abel

def coord : D.G d ≃ V p K × Z p where
  toFun x := (x.v,x.z)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (D.G d) := Fintype.ofEquiv _ coord.symm

def cen (D : Data p K) (d : K) (z : Z p) : D.G d := ⟨0,z⟩
@[simp] theorem cen_v (z : Z p) : (cen D d z).v = 0 := rfl
@[simp] theorem cen_z (z : Z p) : (cen D d z).z = z := rfl
@[simp] theorem cen_zero : cen D d 0 = 1 := rfl
@[simp] theorem cen_add (z t : Z p) : cen D d (z+t) = cen D d z * cen D d t := by
  ext1 <;> simp

def π (x : D.G d) := bar p x.v
@[simp] theorem π_mul (x y : D.G d) : π (x*y) = π x + π y := by simp [π]
@[simp] theorem π_inv (x : D.G d) : π x⁻¹ = -π x := by simp [π]
@[simp] theorem π_one : π (1 : D.G d) = 0 := map_zero _
@[simp] theorem π_cen (z : Z p) : π (cen D d z) = 0 := map_zero _

theorem swap (x y : D.G d) : x*y = cen D d (D.b d x.v y.v) * (y*x) := by
  ext1 <;> simp [b] <;> abel
theorem conj (x y : D.G d) : x*y*x⁻¹ = cen D d (D.b d x.v y.v) * y := by
  rw [swap x y,mul_assoc,mul_inv_cancel_right]
theorem comm (x y : D.G d) : x*y*x⁻¹*y⁻¹ = cen D d (D.b d x.v y.v) := by
  rw [conj,mul_inv_cancel_right]

theorem b_prim {x : D.G d} (hx : x.π ≠ 0) (z : Z p) :
    ∃ y : D.G d, x*y*x⁻¹*y⁻¹ = cen D d z := by
  obtain ⟨w,hw⟩ := D.b_onto d hx z
  exact ⟨⟨w,0⟩,by rw [comm,← hw]⟩

theorem b_nonzero {x : D.G d} (hx : x.v ≠ 0) (z : ZMod p × ZMod p) :
    ∃ y : D.G d, x*y*x⁻¹*y⁻¹ = cen D d (small p z) := by
  by_cases h : x.π = 0
  · obtain ⟨v,hv⟩ := ker_bar h
    obtain ⟨w,hw⟩ := D.β_onto (x := v) (fun hz => hx (by rw [hv,hz,map_zero])) z
    refine ⟨⟨liftV p w,0⟩,?_⟩
    rw [comm,hv,b_small]; simp [hw]
  exact b_prim h _

theorem central_iff (x : D.G d) : x ∈ Subgroup.center (D.G d) ↔ x.v = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,hz⟩ := exists_ne (0 : ZMod p × ZMod p)
    obtain ⟨y,hy⟩ := b_nonzero hn z
    rw [← h y,mul_inv_cancel_right,mul_inv_cancel] at hy
    exact hz (small_inj ((congrArg G.z hy.symm).trans (map_zero _).symm))
  intro h y
  ext1 <;> simp [h,add_comm]

