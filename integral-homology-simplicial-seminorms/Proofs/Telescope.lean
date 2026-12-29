module

public import Proofs.Triangle

@[expose] public section

namespace ZeroSeminorm.Shear

open Diagonal SemidirectProduct Multiplicative Finset
noncomputable section

variable {D : Type} [Group D]

def telescope (g : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ i ∈ range n, g i
  | .negSucc n => -∑ i ∈ range (n+1), g (Int.negSucc i)

theorem telescope_next (g : ℤ → ℝ) (k : ℤ) : telescope g (k+1) = telescope g k + g k := by
  cases k with
  | ofNat n => exact sum_range_succ _ _
  | negSucc n =>
    cases n with
    | zero => change telescope g 0 = _;simp [telescope]
    | succ n =>
      change telescope g (.negSucc n) = _
      rw [telescope,telescope,sum_range_succ (n:=n+1)]
      ring

def delay (r : Base D → ℝ) (k : ℤ) (x : Base D) :=
  telescope (fun i => r (stage (i-k) x)) k

theorem delay_next (r : Base D → ℝ) (k : ℤ) (x : Base D) :
    delay r (k+1) (stage 1 x) = delay r k x + r x := by
  unfold delay
  simp only [← stage_add,show ∀ i : ℤ, i - (k+1) + 1 = i-k by intro;ring,telescope_next,
    sub_self,stage_zero]

def before (D : Type) [Group D] (g : Over D) := g.left

def wait (r : Base D → ℝ) : C (Over D) 2 := fun t =>
  delay r (t 0).right.toAdd ((t 0).left⁻¹ * (t 1).left)

def adjusted (B : C (Base D) 3) (r : Base D → ℝ) : C (Over D) 3 :=
  fun t => B (before D ∘ t) - d (wait r) t

theorem d_adjusted (B : C (Base D) 3) (r : Base D → ℝ) (t : Fin 4 → Over D) :
    d (adjusted B r) t = d B (before D ∘ t) := by
  have H := congrFun (dd (wait r)) t
  change _ = 0 at H
  rw [d] at H; rw [d,d]
  simp only [adjusted,mul_sub,sum_sub_distrib]
  rw [H,sub_zero]
  rfl

theorem shift_wait (r : Base D → ℝ) (x y : Over D) :
    wait r ![step D*x,step D*y] = wait r ![x,y] + r (x.left⁻¹*y.left) := by
  change delay r (1 + x.right.toAdd)
    ((1 * stage 1 x.left)⁻¹ * (1 * stage 1 y.left)) = _
  rw [one_mul,one_mul,← map_inv,← map_mul,add_comm,delay_next]
  rfl

theorem invariant_adjusted (B : C (Base D) 3) (hi : invariant B) (r : Base D → ℝ)
    (hr : ∀ t : Fin 3 → Base D, B (stage 1 ∘ t) - B t =
      r ((t 1)⁻¹*t 2) - r ((t 0)⁻¹*t 2) + r ((t 0)⁻¹*t 1)) :
    invariant (adjusted B r) := by
  let S : Subgroup (Over D) := {
    carrier := {g | ∀ t, adjusted B r (fun i => g*t i) = adjusted B r t}
    one_mem' := fun t => by simp
    mul_mem' := by
      intro a b ha hb t
      simp only [mul_assoc];exact (ha _).trans (hb t)
    inv_mem' := by
      intro a ha t
      have hh := ha (fun i => a⁻¹*t i)
      simpa using hh.symm
  }
  have h₁ : step D ∈ S := by
    intro t
    have H : before D ∘ (fun i => step D * t i) = stage 1 ∘ (before D ∘ t) := by
      funext i
      exact one_mul _
    rw [adjusted,adjusted,H,triangle,triangle,shift_wait,shift_wait,shift_wait]
    have he := hr (before D ∘ t)
    simp only [Function.comp_apply,before] at he ⊢
    linarith
  have h₂ (x : Base D) : inl x ∈ S := by
    intro t
    have H : before D ∘ (fun i => inl x * t i) = fun i => x * (before D ∘ t) i := by
      funext i
      change x * stage 0 (t i).left = x * (t i).left
      rw [stage_zero]
    have HH (y z : Over D) : wait r ![inl x*y,inl x*z] = wait r ![y,z] := by
      change delay r (0 + y.right.toAdd)
        ((x * stage 0 y.left)⁻¹ * (x * stage 0 z.left)) = _
      rw [zero_add,stage_zero,stage_zero,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      rfl
    rw [adjusted,adjusted,H,hi,triangle,triangle,HH,HH,HH]
  intro g
  change g ∈ S
  have h₃ : inr g.right ∈ S := by
    have hh := S.zpow_mem h₁ g.right.toAdd
    rw [step,← map_zpow,← ofAdd_zsmul,smul_eq_mul,mul_one,ofAdd_toAdd] at hh
    exact hh
  exact (show inl g.left * inr g.right = g by simp) ▸ S.mul_mem (h₂ g.left) h₃

end
end ZeroSeminorm.Shear
