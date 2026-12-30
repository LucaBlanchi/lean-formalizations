module
public import Proofs.Volume.Paths
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

structure Form (v : F → F → F → ℝ) : Prop where
  zero : ∀ x y, v x y 1 = 0
  back : ∀ x y, v x y y⁻¹ = 0
  left : ∀ x y, v x 1 y = 0
  coc : ∀ x y z w, v y z w - v (x*y) z w + v x (y*z) w - v x y (z*w) + v x y z = 0

def prim (v : F → F → F → ℝ) (x y : F) := path (v x) y

variable {v : F → F → F → ℝ}
@[simp] lemma prim_one (x : F) : prim v x 1 = 0 := path_one _

lemma prim_more (x y : F) (i : Bool) :
    prim v x (y*FreeGroup.of i) = prim v x y + v x y (FreeGroup.of i) := path_letter _ _ _

lemma prim_gen (hv : Form v) (x : F) (i : Bool) : prim v x (FreeGroup.of i) = 0 := by
  simpa [hv.left] using prim_more (v:=v) x 1 i

lemma prim_invgen (hv : Form v) (x : F) (i : Bool) : prim v x (FreeGroup.of i)⁻¹ = 0 := by
  have h := prim_more (v:=v) x (FreeGroup.of i)⁻¹ i
  have e := hv.back x (FreeGroup.of i)⁻¹
  rw [inv_inv] at e
  simpa [e,eq_comm] using h

lemma prim_eq (hv : Form v) (x y z : F) :
    prim v y z - prim v (x*y) z + prim v x (y*z) - prim v x y = v x y z := by
  induction z using FreeGroup.induction_on generalizing x y with
  | one => simp [hv.zero]
  | of i => rw [prim_more,prim_gen hv,prim_gen hv];ring
  | inv_of i ih =>
    let s := FreeGroup.of i
    have e := hv.coc x y s⁻¹ s
    rw [inv_mul_cancel,hv.zero] at e
    have ez := ih x (y*s⁻¹)
    rw [inv_mul_cancel_right,prim_gen hv,prim_gen hv] at ez
    have h (u : F) : v u s⁻¹ s = 0 := by simpa using hv.back u s⁻¹
    change prim v y s⁻¹ - prim v (x*y) s⁻¹ + prim v x (y*s⁻¹) - prim v x y = v x y s⁻¹
    rw [show ∀ x, prim v x s⁻¹ = 0 from fun x => prim_invgen hv x i,
        show ∀ x, prim v x s⁻¹ = 0 from fun x => prim_invgen hv x i]
    unfold s at *
    linarith [h y,h (x*y)]
  | mul z w iz iw =>
    have e := iw x (y*z)
    rw [← mul_assoc x] at e
    rw [← mul_assoc]
    have a := hv.coc x y z w
    linarith [iw y z,iw (x*y) z,iz x y]

end ZeroSeminorm.Vol
