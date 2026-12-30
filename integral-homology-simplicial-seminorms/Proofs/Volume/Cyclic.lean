module
public import Proofs.Volume.Primitive

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma path_add {u : F → F → ℝ} (hu : ∀ x, u x 1 = 0)
    (hc : ∀ x y z, u y z - u (x*y) z + u x (y*z) - u x y = 0) (x y : F) :
    path u (x*y) = path u x + path u y + u x y := by
  induction y using FreeGroup.induction_on generalizing x with
  | one => simp [hu]
  | of i =>
    have e := hc 1 1 (FreeGroup.of i)
    simp only [one_mul,hu] at e
    have h := path_letter u 1 i
    rw [one_mul,path_one] at h
    rw [path_letter];linarith
  | inv_of i ih =>
    have e := hc x (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel,hu] at e
    have s := ih (x*(FreeGroup.of i)⁻¹)
    have t := ih (FreeGroup.of i)⁻¹
    rw [inv_mul_cancel_right] at s
    rw [inv_mul_cancel,path_one] at t
    linarith
  | mul y z iy iz => rw [← mul_assoc,iz,iy,iz]; linarith [hc x y z]

variable {v : F → F → F → ℝ}
lemma prim_left (hv : Form v) (x : F) : prim v 1 x = 0 := by
  simpa [hv.left] using prim_eq hv 1 1 x

def jump (v : F → F → F → ℝ) (x y : F) := prim v (φ x) (φ y) - prim v x y
def q (v : F → F → F → ℝ) := path (jump v)

lemma q_add (hv : Form v) (hφ : ∀ x y z, v (φ x) (φ y) (φ z) = v x y z) (x y : F) :
    q v (x*y) = q v x + q v y + prim v (φ x) (φ y) - prim v x y := by
  have hc (a b c : F) : jump v b c - jump v (a*b) c +
      jump v a (b*c) - jump v a b = 0 := by
    simp only [jump,map_mul]
    have h := prim_eq hv (φ a) (φ b) (φ c)
    rw [hφ] at h
    linarith [prim_eq hv a b c]
  rw [q,path_add (by simp [jump]) hc,jump]
  ring

def step (v : F → F → F → ℝ) : Equiv.Perm (F × ℝ) where
  toFun p := (φ p.1,p.2 + q v p.1)
  invFun p := (φ.symm p.1,p.2 - q v (φ.symm p.1))
  left_inv := by rintro ⟨x,n⟩; simp
  right_inv := by rintro ⟨x,n⟩; simp

def act : Multiplicative ℤ →* MulAut F := zpowersHom _ φ

def Q (v : F → F → F → ℝ) (i : Multiplicative ℤ) (x : F) :=
  ((step v ^ i.toAdd) (x,0)).2

abbrev E := SemidirectProduct F (Multiplicative ℤ) act
def meridian : E := SemidirectProduct.inr (Multiplicative.ofAdd 1)
def longitude : E := SemidirectProduct.inl c

end ZeroSeminorm.Vol
