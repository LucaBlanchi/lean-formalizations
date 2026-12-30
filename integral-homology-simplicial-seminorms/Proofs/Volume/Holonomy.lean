module
public import Proofs.Volume.Regular
public import Proofs.Volume.Bundle
public import Proofs.Volume.Ideal
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

def mat (u v w z : ℂ) (h : u*z-v*w = 1) : Equiv.Perm Point where
  toFun p := (u*p.1+v*p.2,w*p.1+z*p.2)
  invFun p := (z*p.1-v*p.2,u*p.2-w*p.1)
  left_inv p := by
    apply Prod.ext <;> dsimp
    · linear_combination p.1*h
    · linear_combination p.2*h
  right_inv p := by
    apply Prod.ext <;> dsimp
    · linear_combination p.1*h
    · linear_combination p.2*h

lemma mat_det (u v w z : ℂ) (h : u*z-v*w = 1) (p r : Point) :
    det (mat u v w z h p) (mat u v w z h r) = det p r := by
  simp [mat,det]
  linear_combination (p.1*r.2-p.2*r.1)*h

def A := mat (2+η) (1-4*η) (1-η) (-1) (by linear_combination -4*eta_sq)
def R := mat 0 (η-1) η (2-η) (by linear_combination -eta_sq)
def T := mat 1 1 0 1 (by norm_num)
def o : Point := (1,0)
def ρ : F →* Equiv.Perm Point := FreeGroup.lift fun i => if i then R else A
@[simp] lemma ρa : ρ a = A := by simp [a,ρ]
@[simp] lemma ρb : ρ b = R := by simp [b,ρ]

end ZeroSeminorm.Vol
