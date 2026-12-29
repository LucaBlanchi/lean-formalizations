module

public import Proofs.Shear

@[expose] public section

namespace ZeroSeminorm.Shear

open Diagonal
noncomputable section

variable {X D : Type} [Group D]

theorem triangle (u : C X 2) (t : Fin 3 → X) :
    d u t = u ![t 1,t 2] - u ![t 0,t 2] + u ![t 0,t 1] := by
  have h₀ : face t 0 = ![t 1,t 2] := by funext i;fin_cases i <;> rfl
  have h₁ : face t 1 = ![t 0,t 2] := by funext i;fin_cases i <;> rfl
  have h₂ : face t 2 = ![t 0,t 1] := by funext i;fin_cases i <;> rfl
  unfold d
  rw [Fin.sum_univ_three,h₀,h₁,h₂]
  norm_num [sign,sub_eq_add_neg]

theorem tetra (B : C X 3) (a b c d' : X) :
    d B ![a,b,c,d'] = B ![b,c,d'] - B ![a,c,d'] + B ![a,b,d'] - B ![a,b,c] := by
  have h₀ : face ![a,b,c,d'] 0 = ![b,c,d'] := by funext i;fin_cases i <;> rfl
  have h₁ : face ![a,b,c,d'] 1 = ![a,c,d'] := by funext i;fin_cases i <;> rfl
  have h₂ : face ![a,b,c,d'] 2 = ![a,b,d'] := by funext i;fin_cases i <;> rfl
  have h₃ : face ![a,b,c,d'] 3 = ![a,b,c] := by funext i;fin_cases i <;> rfl
  unfold d
  rw [Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  norm_num [sign,sub_eq_add_neg]

theorem dd (u : C X 2) : d (d u) = 0 := by
  funext t
  change _ = 0
  have e : t = ![t 0,t 1,t 2,t 3] := by funext i; fin_cases i <;> rfl
  rw [e,tetra]
  simp [triangle]
  ring

structure Twisted (f : Base D → Base D → ℝ) where
  pt : Base D
  cost : ℝ

theorem section_exists (f : Base D → Base D → ℝ)
    (hc : ∀ a b c, f a b + f (a*b) c = f b c + f a (b*c))
    (hf : ∀ a b, f (ground D a) (ground D b) = 0) :
    ∃ r : Base D → ℝ, ∀ a b, r a + r b - r (a*b) = f a b := by
  have h0 : f 1 1 = 0 := by simpa using hf 1 1
  have h1 (a : Base D) : f a 1 = 0 := by
    have H := hc a 1 1
    rw [mul_one,mul_one,h0,zero_add] at H
    exact add_left_cancel (H.trans (add_zero _).symm)
  have h2 (a : Base D) : f 1 a = 0 := by
    have H := hc 1 1 a
    rw [one_mul,one_mul,h0,zero_add] at H
    exact add_left_cancel (H.symm.trans (add_zero _).symm)
  have he {x y : Twisted f} (h : x.pt = y.pt) (k : x.cost = y.cost) : x=y := by
    cases x;cases y;congr
  let _ : Group (Twisted f) := {
    one := ⟨1,0⟩
    mul x y := ⟨x.pt*y.pt, x.cost+y.cost-f x.pt y.pt⟩
    inv x := ⟨x.pt⁻¹,f x.pt⁻¹ x.pt-x.cost⟩
    mul_assoc x y z := he (mul_assoc _ _ _) (by
      change x.cost+y.cost-f x.pt y.pt+z.cost-f (x.pt*y.pt) z.pt =
        x.cost+(y.cost+z.cost-f y.pt z.pt)-f x.pt (y.pt*z.pt)
      linarith [hc x.pt y.pt z.pt])
    one_mul x := he (one_mul _) (show 0 + x.cost - f 1 x.pt = _ by simp [h2])
    mul_one x := he (mul_one _) (show x.cost + 0 - f x.pt 1 = _ by simp [h1])
    inv_mul_cancel x := he (inv_mul_cancel _) (show f x.pt⁻¹ x.pt-x.cost+x.cost-f x.pt⁻¹ x.pt = 0 by ring)
  }
  let projection : Twisted f →* Base D := {
    toFun x := x.pt
    map_one' := rfl
    map_mul' _ _ := rfl
  }
  let u : D →* Twisted f := {
    toFun a := ⟨ground D a,0⟩
    map_one' := he (map_one _) rfl
    map_mul' a b := he (map_mul _ _ _) (show 0 = 0 + 0 - f (ground D a) (ground D b) by rw [hf];norm_num)
  }
  let s := assign u (fun a => (⟨letter a,0⟩ : Twisted f))
  have hs : projection.comp s = MonoidHom.id _ :=
    determined (fun _ => rfl) (fun _ => by unfold s;rw [MonoidHom.comp_apply,letter_value];rfl)
  have hp (x : Base D) : (s x).pt = x := DFunLike.congr_fun hs x
  refine ⟨fun x => (s x).cost,fun x y => ?_⟩
  dsimp only
  rw [map_mul]
  change _ - ((s x).cost + (s y).cost - f (s x).pt (s y).pt) = _
  rw [hp,hp]
  ring


theorem normalized (B : C (Base D) 3) (hi : invariant B) (x y z : Base D) :
    B ![x,y,z] = B ![1,x⁻¹*y,x⁻¹*z] := by
  rw [← hi x⁻¹]
  congr 1
  funext i;fin_cases i <;> simp

theorem primitive_exists (B : C (Base D) 3) (hi : invariant B) (hc : d B = 0)
    (hg : ∀ t, B (ground D ∘ t) = 0) :
    ∃ r : Base D → ℝ, ∀ t : Fin 3 → Base D,
      B t = r ((t 1)⁻¹*t 2) - r ((t 0)⁻¹*t 2) + r ((t 0)⁻¹*t 1) := by
  let f (x y : Base D) := B ![1,x,x*y]
  have h (x y z : Base D) : B ![x,y,z] = f (x⁻¹*y) (y⁻¹*z) := by
    rw [normalized _ hi]
    simp [f,mul_assoc]
  have he (x y z : Base D) : f x y + f (x*y) z = f y z + f x (y*z) := by
    have H := congrFun hc ![1,x,x*y,x*y*z]
    rw [tetra,h x,inv_mul_cancel_left,inv_mul_cancel_left] at H
    change f y z - f (x*y) z + B ![1,x,x*y*z] - f x y = 0 at H
    rw [mul_assoc] at H
    change f y z - f (x*y) z + f x (y*z) - f x y = 0 at H
    linarith
  have hh (a b : D) : f (ground D a) (ground D b) = 0 := by
    have H : ground D ∘ ![1,a,a*b] = ![1,ground D a,ground D a * ground D b] := by
      funext i;fin_cases i <;> simp
    unfold f;rw [← H]
    exact hg _
  obtain ⟨r,hr⟩ := section_exists f he hh
  refine ⟨r,fun t => ?_⟩
  have ht : t = ![t 0,t 1,t 2] := by funext i;fin_cases i <;> rfl
  conv_lhs => rw [ht,h,← hr]
  rw [mul_assoc,mul_inv_cancel_left]
  ring

end
end ZeroSeminorm.Shear
