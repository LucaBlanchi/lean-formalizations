module

public import Proofs.Orbit
public import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

/-- Finite quotients of the two-dimensional affine model. -/
@[ext] structure G (p M : ℕ) where
  x : ZMod (p^M)
  y : ZMod (p^M)

variable {p M : ℕ} [hp : Fact p.Prime]

def scale (x : ZMod (p^M)) := 1 + (p:ZMod (p^M))^2*x

instance : One (G p M) := ⟨⟨0,0⟩⟩
instance : Mul (G p M) := ⟨fun g f => ⟨g.x + scale g.x * f.x,g.y + scale g.x * f.y⟩⟩
instance : Inv (G p M) := ⟨fun g =>
  let t := ↑(isUnit_shape g.x).unit⁻¹
  ⟨t * (-g.x),t * (-g.y)⟩⟩

omit hp in
theorem mulx (a b : G p M) : (a*b).x = a.x + scale a.x*b.x := rfl
omit hp in
theorem muly (a b : G p M) : (a*b).y = a.y + scale a.x*b.y := rfl
omit hp in
theorem idG : (1 : G p M) = ⟨0,0⟩ := rfl
theorem invG (g : G p M) : g⁻¹ = ⟨↑(isUnit_shape g.x).unit⁻¹ * (-g.x),
    ↑(isUnit_shape g.x).unit⁻¹ * (-g.y)⟩ := rfl

instance : Group (G p M) :=
  Group.ofRightAxioms
    (by intro a b c; ext <;> simp only [mulx,muly,scale] <;> ring)
    (by intro a; ext <;> simp [mulx,muly,idG])
    (by
      intro a
      have e : scale a.x * ↑(isUnit_shape a.x).unit⁻¹ = 1 :=
        Units.mul_inv (isUnit_shape a.x).unit
      ext <;> simp [mulx,muly,invG,idG,← mul_assoc,e])

def h (p M : ℕ) : G p M := ⟨1,0⟩
def a (p M : ℕ) : G p M := ⟨0,1⟩

theorem h_pow (n : ℕ) : h p M ^ n = ⟨orbit p M n,0⟩ := by
  induction n with
  | zero => rw [pow_zero]; simp [orbit,idG]
  | succ n ih =>
    rw [pow_succ,ih,orbit_add]
    change G.mk (_ + scale _ * 1) (_ + scale _ * 0) = _
    rw [scale,shape]
    simp [orbit]

theorem a_pow (n : ℕ) : a p M ^ n = ⟨0,n⟩ := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero]; rfl
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    change G.mk (0 + scale _ * 0) (_ + scale _ * 1) = _
    simp [scale]

theorem generated (g : G p M) : ∃ i j : ℕ, g = a p M ^ i * h p M ^ j := by
  obtain ⟨j,hj⟩ := (orbit_bijective (p := p) (M := M)).surjective g.x
  refine ⟨g.y.val,j.val,?_⟩
  rw [a_pow,h_pow,ZMod.natCast_zmod_val]
  ext <;> simp [mulx,muly,scale,hj]

theorem h_period : h p M ^ (p^M) = 1 := by
  rw [h_pow,(orbit_zero _).mpr dvd_rfl]
  rfl

theorem a_period : a p M ^ (p^M) = 1 := by
  rw [a_pow,ZMod.natCast_self]
  rfl

variable (K : Type) [Field K]

def right (g : G p M) : Module.End K (Grid p M K) where
  toFun f x y := f (G.mk x y * g).x (G.mk x y * g).y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit hp in
theorem right_one : right K (1 : G p M) = 1 := by
  apply LinearMap.ext
  intro f
  funext x y
  simp [right,mulx,muly,idG]

theorem right_mul (g k : G p M) : right K (g*k) = right K g * right K k := by
  apply LinearMap.ext
  intro f
  funext x y
  rw [Module.End.mul_apply]
  change f (G.mk x y * (g*k)).x (G.mk x y * (g*k)).y = _
  rw [← mul_assoc]
  rfl

theorem right_pow (g : G p M) (n : ℕ) : right K (g^n) = right K g ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,right_one]
  | succ n ih => rw [pow_succ,pow_succ,right_mul,ih]

theorem A_right : A p M K = right K (a p M) := by
  apply LinearMap.ext
  intro f
  funext x y
  simp [A,right,a,mulx,muly,scale]

theorem A_period : A p M K ^ (p^M) = 1 := by
  rw [A_right,← right_pow,a_period,right_one]

def turn (x : ZMod (p^M)) : Fin (p^M) ≃ ZMod (p^M) :=
  Equiv.ofBijective (fun i => x+scale x*orbit p M i.val) (by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,ZMod.card]
    refine ⟨?_,rfl⟩
    intro i j h
    apply orbit_bijective.injective
    exact (isUnit_shape x).mul_right_inj.mp (add_left_cancel h))

theorem P_right : P p M K =
    ((p^M : ℕ) : K)⁻¹ • ∑ i ∈ range (p^M), right K (h p M) ^ i := by
  apply LinearMap.ext
  intro f
  funext x
  change ((p^M : ℕ) : K)⁻¹ • ∑ i, f i = _
  rw [LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,Finset.sum_apply]
  congr 1
  rw [← (turn x).sum_comp f,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← right_pow,h_pow]
  funext y
  change f _ _ = f (x+scale x*orbit p M i.val) (y+scale x*0)
  rw [mul_zero,add_zero]
  rfl

end PadicBetti.Affine
