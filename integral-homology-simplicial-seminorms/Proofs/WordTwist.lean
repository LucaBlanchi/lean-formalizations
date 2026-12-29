module

public import Proofs.WordCells

@[expose] public section

namespace ZeroSeminorm.Words

open Digits

noncomputable section

abbrev TwoQuot (G : Type) [Group G] := Chains ℤ G 2 ⧸ LinearMap.range (lower G ℤ 2)

variable {G V : Type} [Group G] [AddCommGroup V] (f : TwoQuot G →ₗ[ℤ] V)

def co (x y : G) : V := f (quotientMap G 2 (cell x y))

theorem cocycle (x y z : G) :
    co f x y + co f (x*y) z = co f y z + co f x (y*z) := by
  have H := congrArg f (quotient_bd (prism x y z))
  rw [prism_boundary] at H
  simp only [map_sub,map_add,map_zero] at H
  unfold co
  exact Eq.symm (sub_eq_zero.mp (by convert H using 1;abel))

theorem co_one (x : G) : co f x 1 = co f 1 1 := by
  simpa using cocycle f x 1 1

theorem one_co (x : G) : co f 1 x = co f 1 1 := by
  simpa using (cocycle f 1 1 x).symm

/-- Central extension associated to a possibly non-normalized cocycle. -/
@[ext] structure Twist (f : TwoQuot G →ₗ[ℤ] V) where
  x : G
  y : V

instance : Group (Twist f) where
  one := ⟨1,-co f 1 1⟩
  mul a b := ⟨a.x*b.x,a.y+b.y+co f a.x b.x⟩
  inv a := ⟨a.x⁻¹,-co f 1 1 - a.y - co f a.x⁻¹ a.x⟩
  mul_assoc a b c := by
    apply Twist.ext
    · exact mul_assoc _ _ _
    · change a.y + b.y + co f a.x b.x + c.y + co f (a.x*b.x) c.x =
        a.y + (b.y + c.y + co f b.x c.x) + co f a.x (b.x*c.x)
      rw [show a.y + b.y + co f a.x b.x + c.y + co f (a.x*b.x) c.x =
        a.y + b.y + c.y + (co f a.x b.x + co f (a.x*b.x) c.x) by abel,
        cocycle];abel
  one_mul a := by
    apply Twist.ext
    · exact one_mul _
    · change -co f 1 1 + a.y + co f 1 a.x = a.y
      rw [one_co f a.x];abel
  mul_one a := by
    apply Twist.ext
    · exact mul_one _
    · change a.y + -co f 1 1 + co f a.x 1 = a.y
      rw [co_one f a.x];abel
  inv_mul_cancel a := by
    apply Twist.ext
    · exact inv_mul_cancel _
    · change -co f 1 1 - a.y - co f a.x⁻¹ a.x + a.y + co f a.x⁻¹ a.x = -co f 1 1
      abel

def project : Twist f →* G where
  toFun := Twist.x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem silent (s : G →* Twist f) (h : ∀ a, project f (s a) = a) {z : TwoQuot G}
    (hz : z ∈ Homology G 1) : f z = 0 := by
  have H (a b : G) : (s (a*b)).y = (s a).y + (s b).y + co f a b := by
    rw [map_mul]
    change (s a).y + (s b).y + co f (project f (s a)) (project f (s b)) = _
    rw [h,h]
  let L : Chains ℤ G 1 →ₗ[ℤ] V := Finsupp.linearCombination ℤ (fun x => -(s (x 0)).y)
  have E (a : G) : L (edge a) = -(s a).y := by
    rw [← show ![a] 0 = a from rfl,edge_single]
    simp [L]
  have C : f.comp (quotientMap G 2) = L.comp (lower G ℤ 1) := by
    apply Finsupp.lhom_ext
    intro x c
    rw [show Finsupp.single x c = c • Finsupp.single x (1:ℤ) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,← cell_single]
    congr 1
    rw [LinearMap.comp_apply,LinearMap.comp_apply,cell_boundary,map_add,map_sub,E,E,E,H (x 0) ((x 0)⁻¹*x 1)]
    unfold co
    abel
  obtain ⟨x,hx,rfl⟩ := hz
  change lower G ℤ 1 x = 0 at hx
  exact (LinearMap.congr_fun C x).trans (by rw [LinearMap.comp_apply,hx,map_zero])

end
end ZeroSeminorm.Words
