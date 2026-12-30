module
public import Proofs.Torus.Split
public import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

def values (k : ℕ) : Set ℤ :=
  let u := (coeff k).1
  let v := (coeff k).2
  {n | ∃ x y : Six, difference u v x = 0 ∧ difference u v y = 0 ∧ pairing x y = n}

theorem values_eq_proof (k : ℕ) : values k = {n | 10 * 11^k ∣ n} := by
  have hs := split_proof k
  unfold values
  cases h : coeff k with
  | mk u v =>
    rw [h] at hs
    obtain ⟨P,Q,hd,hp⟩ := hs
    have ker (x : Six) (hx : difference u v x = 0) : ∃ t d, x = P (tailPair t d) := by
      obtain ⟨z,rfl⟩ := P.surjective x
      rw [hd, map_eq_zero_iff Q Q.injective] at hx
      refine ⟨z 4,z 5,congrArg P ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact congrFun hx 0 | exact congrFun hx 1 |
        exact congrFun hx 2 | exact congrFun hx 3
    ext n
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨t,d,rfl⟩ := ker x hx
      obtain ⟨t',d',rfl⟩ := ker y hy
      exact ⟨t*t', by rw [hp, mul_assoc]⟩
    · rintro ⟨t,rfl⟩
      have kz (r : ℤ) : difference u v (P (tailPair r 0)) = 0 := by
        rw [hd, show truncate (tailPair r 0) = 0 by funext i; fin_cases i <;> rfl, map_zero]
      exact ⟨_,_,kz t,kz 1,by rw [hp, mul_one]⟩

theorem distinct_proof : Injective values := by
  intro i j h
  rw [values_eq_proof,values_eq_proof] at h
  have hi : 10*(11:ℤ)^i ∣ 10*11^j := by
    change 10*11^j ∈ {n : ℤ | 10 * 11^i ∣ n}
    rw [h]
    exact dvd_refl _
  have hj : 10*(11:ℤ)^j ∣ 10*11^i := by
    change 10*11^i ∈ {n : ℤ | 10 * 11^j ∣ n}
    rw [← h]
    exact dvd_refl _
  exact (pow_right_strictMono₀ (show (1:ℤ) < 11 by decide)).injective
    (mul_left_cancel₀ (by decide : (10:ℤ) ≠ 0)
      (le_antisymm (Int.le_of_dvd (by positivity) hi) (Int.le_of_dvd (by positivity) hj)))

end ProductRigidity.Torus
