module

public import Proofs.Canonical

@[expose] public section
open Finset Equiv
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K L : Family} {p q n : ℕ}

theorem duplicate (f : Co K n) (x : K.obj p) (e : Fin n → Fin p)
    (i j : Fin n) (hne : i ≠ j) (he : e i = e j) :
    alternating f (basis (K.res x e)) = 0 := by
  have h : e ∘ swap i j = e := by
    funext k
    by_cases v : k = i
    · simp [v,he]
    by_cases w : k = j
    · simp [w,he]
    rw [Function.comp_apply,swap_apply_of_ne_of_ne v w]
  have z := eval_swap f (K.res x e) i j hne
  rw [K.compose,h] at z
  linarith

theorem AW_cross_basis (f : Co K (p+1)) (g : Co L (q+1)) (x : K.obj (p+1)) (y : L.obj (q+1)) :
    AW (alternating f) g (cross K L p q (basis x) (basis y)) =
    alternating f (basis x) * g (basis y) := by
  rw [cross,fromGrid_basis,← LinearMap.comp_apply]
  refine (stair_eval p q (p+q) rfl _ ?_).trans ?_
  · intro l i j hij hi hj he
    rw [LinearMap.comp_apply,gridMap_basis,AW_basis]
    simp only [K.compose,L.compose]
    rw [duplicate f x _ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
      (by simp [Fin.ext_iff] at *; exact hij) he,zero_mul]
  · rw [LinearMap.comp_apply,gridMap_basis,AW_basis]
    simp only [K.compose,L.compose,Function.comp_assoc,canonical_front,canonical_back,
      K.identity,L.identity]

theorem AW_cross (f : Co K (p+1)) (g : Co L (q+1)) (x : C K (p+1)) (y : C L (q+1)) :
    AW (alternating f) g (cross K L p q x y) = alternating f x * g y := by
  induction x using Chain.linear_induction with
  | hz => simp
  | hs x x' h h' => simp only [map_add,LinearMap.add_apply,h,h',add_mul]
  | hm c x h => simp only [map_smul, LinearMap.smul_apply,h,smul_eq_mul,mul_assoc]
  | hb a =>
    induction y using Chain.linear_induction with
    | hz => simp
    | hs y y' h h' => simp only [map_add,h,h',mul_add]
    | hm c y h => simp only [map_smul,h,smul_eq_mul]; ring
    | hb b => exact AW_cross_basis f g a b

theorem cross_cycle (h : 0 < p+q) (x : C K (p+1)) (y : C L (q+1))
    (hx : bd K p x = 0) (hy : bd L q y = 0) :
    bd (product K L) (p+q) (cross K L p q x y) = 0 := by
  simp [bd_cross h,hx,hy]

/-- The lower estimate on representatives in arbitrary simplex families. -/
theorem product_bound (hp : 2 ≤ p) (hq : 2 ≤ q) (x : C K (p+1)) (y : C L (q+1))
    (hx : bd K p x = 0) (hy : bd L q y = 0) :
    (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * volume K (p+1) x * volume L (q+1) y ≤
    volume (product K L) (p+q+1) (cross K L p q x y) := by
  obtain ⟨f,hf,bf,ef⟩ := norming x
  obtain ⟨g,hg,bg,eg⟩ := norming y
  have c := AW_bound hp hq f g hf hg bf bg
  have z := AW_closed (alternating f) (alternating g) (alt_closed f hf) (alt_closed g hg)
  have e := dual_estimate (cross K L p q x y) _ (alt_closed _ z) (by split <;> norm_num) c
  rw [alternating,LinearMap.comp_apply,alt_cycles _ z _ (cross_cycle (by omega) x y hx hy),
    AW_cross,alternating,alternating,LinearMap.comp_apply,LinearMap.comp_apply,
    alt_cycles f hf x hx,alt_cycles g hg y hy,ef,eg] at e
  have d := (le_abs_self _).trans e
  split_ifs at * <;> linarith

end
end ProductVolume.Singular
