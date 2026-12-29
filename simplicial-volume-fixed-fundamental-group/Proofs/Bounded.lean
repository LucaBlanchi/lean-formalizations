module

public import Proofs.Double

@[expose] public section

namespace DenseSpectrum

open scoped Classical
noncomputable section

def Cocycle {G V : Type*} [Group G] [AddCommGroup V] (f : G → G → V) : Prop :=
  ∀ x y z, f x y + f (x*y) z = f x (y*z) + f y z

def δ {G V : Type*} [Group G] [AddCommGroup V] (u : G → V) (x y : G) :=
  u x + u y - u (x*y)

variable (v : Profile)

def χ (x y : D) : ℝ := value (transport v x.val.right) y.val.left

theorem χ_cocycle : Cocycle (χ v) := by
  intro x y z
  have he (g h : Base) (w : FreeGroup X) :
      value (transport v (g*h)) w = value (transport v g) (act h w) + value (transport v h) w := by
    rw [value_action]
    induction w using FreeGroup.induction_on with
    | one => simp [value]
    | of a => simp [value,transport_mul v]
    | inv_of a _ => simp [value,transport_mul v,add_comm]
    | mul a b ha hb => rw [value_mul,value_mul,value_mul,ha,hb];ring
  unfold χ
  rw [Subgroup.coe_mul,Subgroup.coe_mul,mult_right,mult_left,he,value_mul]
  ring

def Ψ (u : D) := score (potential₂ v) u.val.left

def witness (x y : D) : ℝ := χ v x y + δ (Ψ v) x y

theorem witness_cocycle : Cocycle (witness v) := by
  intro x y z
  unfold witness δ
  rw [mul_assoc]
  linarith [χ_cocycle v x y z]

theorem witness_bounded (x y : D) : |witness v x y| ≤ 18 := by
  have he : score (potential₂ v) (act x.val.right y.val.left) - Ψ v y = χ v x y := by
    rw [score_action]
    have h := weight_change (potential₂ v)
      (fun a b => potential₂ v (x.val.right • a) (x.val.right • b))
      (transport v x.val.right) (fun a b _ => potential₂_change v _ a b) (alternating_mem y)
    rwa [FreeGroup.mk_toWord] at h
  have hh := abs_le.mp (score_bound (potential₂_skew v) (by norm_num) (potential₂_bound v)
    x.val.left (act x.val.right y.val.left))
  change -_ ≤ Ψ v (x*y) - Ψ v x - score (potential₂ v) (act x.val.right y.val.left) ∧ Ψ v (x*y) - Ψ v x - score (potential₂ v) (act x.val.right y.val.left) ≤ 3*6 at hh
  unfold witness δ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def primitive (g : Base) := transport v g origin + Ψ v (i₁ g)

theorem primitive_edge {a : Base} (ha : a ∈ edge) : primitive v a = defect v a := by
  rw [primitive,transport_origin v ha,← agree _ ha]
  change defect v a + score (potential₂ v) 1 = _
  simp [score,weight]

theorem first_zero (g h : Base) : witness v (i₀ g) (i₀ h) = 0 := by
  unfold witness δ
  rw [← map_mul]
  have he (k : Base) : Ψ v (i₀ k) = 0 := by
    change score (potential₂ v) 1 = 0
    simp [score,weight]
  have hh : χ v (i₀ g) (i₀ h) = 0 := by
    change value (transport v g) 1 = 0
    simp [value]
  rw [he,he,he,hh];ring

theorem last_primitive (g h : Base) : witness v (i₁ g) (i₁ h) = δ (primitive v) g h := by
  have hh : χ v (i₁ g) (i₁ h) = transport v g origin - transport v g (h • origin) :=
    value_pair (transport v g) origin (h • origin)
  unfold witness δ primitive
  rw [hh, ← map_mul,transport_mul v];ring

end
end DenseSpectrum
