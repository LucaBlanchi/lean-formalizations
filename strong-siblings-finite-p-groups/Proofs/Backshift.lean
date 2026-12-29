module
public import Proofs.Quadratic
public import Proofs.Move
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

def Sshift (D : Data p K) (t : Triple p) : EndK p K :=
  planeMap p 0 0 0 (-(algebraMap (ZMod p) K t.2.2 * D.α))
def Zshift (t : Triple p) : EndK p (ZMod p) := planeMap p 0 (-t.2.2) t.1 t.2.1

theorem err_shift (D : Data p K) (d : K) (t : Triple p) (x y : V p K) :
    D.err d (d+D.poly t) (Sshift D t) (bar p x) (bar p y) =
      small p ((Zshift t) (bar p (D.c d x y))) := by
  let i := algebraMap (ZMod p) K
  let w := red p x.1 * red p y.2
  have H (s : ZMod p) (u : K) : D.f (i s * u) = s * D.f u := by
    rw [show i s * u = s • u from (Algebra.smul_def s u).symm,map_smul]; rfl
  apply congrArg (small p)
  apply Prod.ext
  · change D.f _ = _
    simp only [Sshift,planeMap,Zshift,LinearMap.coe_mk,AddHom.coe_mk,c,bar_fst,bar_snd,
      zero_mul,zero_add,map_mul,red_φ,red_u]
    change D.f _ = -t.2.2 * D.f (D.α*w)
    rw [← H,show i (-t.2.2) = - i t.2.2 from map_neg (algebraMap (ZMod p) K) _]
    congr 1; dsimp [w,i]; ring
  · change D.f _ = _
    simp only [Sshift,planeMap,Zshift,LinearMap.coe_mk,AddHom.coe_mk,c,bar_fst,bar_snd,
      zero_mul,zero_add,map_mul,red_φ,red_u,add_sub_cancel_left]
    change D.f _ = t.1 * D.f w + t.2.1 * D.f (D.α*w)
    rw [← H,← H,← map_add]
    congr 1; dsimp [w,i,poly]; ring

def shearEquiv (S : EndK p K) : V p K ≃ V p K where
  toFun := shear S
  invFun x := x - small p (S (bar p x))
  left_inv x := by simp [shear]
  right_inv x := by simp [shear]

def shiftEquiv (D : Data p K) (d : K) (t : Triple p) :
    D.G d ≃* D.G (d + D.poly t) where
  toEquiv := coord.trans (((shearEquiv (Sshift D t)).prodCongr
    (shearEquiv (Zshift t))).trans coord.symm)
  map_mul' x y := by
    change (⟨shear (Sshift D t) (x*y).v,shear (Zshift t) (x*y).z⟩ :
      D.G (d + D.poly t)) = ⟨shear (Sshift D t) x.v,shear (Zshift t) x.z⟩ *
           ⟨shear (Sshift D t) y.v,shear (Zshift t) y.z⟩
    ext1
    · exact shear_add _ _ _
    change shear (Zshift t) (x.z+y.z+D.c d x.v y.v) =
      shear (Zshift t) x.z + shear (Zshift t) y.z +
        D.c (d+D.poly t) (shear (Sshift D t) x.v) (shear (Sshift D t) y.v)
    rw [shear_add,shear_add,D.shear_c d,err_shift]
    rfl

