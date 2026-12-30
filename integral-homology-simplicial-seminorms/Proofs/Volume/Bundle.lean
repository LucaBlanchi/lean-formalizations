module
public import Proofs.Volume.Iterate

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Multiplicative SemidirectProduct
variable {v : F → F → F → ℝ}

def B (v : F → F → F → ℝ) (x y : E) := prim v x.left (act x.right y.left) + Q v x.right y.left

lemma delta_B (hv : Form v) (hp : ∀ x y z, v (φ x) (φ y) (φ z) = v x y z) (x y z : E) :
    B v y z - B v (x*y) z + B v x (y*z) - B v x y =
      v x.left (act x.right y.left) (act (x.right*y.right) z.left) := by
  simp only [B,mul_left,mul_right,Q_add,Q_mul hv hp,map_mul,MulAut.mul_apply]
  linarith [prim_eq hv x.left (act x.right y.left) (act x.right (act y.right z.left))]

lemma commute_tc : Commute meridian longitude := by
  change meridian * longitude = longitude * meridian
  ext <;> simp [meridian,longitude,φc]

end ZeroSeminorm.Vol
