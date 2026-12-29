module

public import Proofs.ModelFacts

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F X : Type*} [DecidableEq F] {I : Type} [Fintype I] {p P J k : ℕ}
    {B : Matrix X F ℤ} {s : I → X} {w : X → ℤ}

theorem lift_closed (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (e : Boundary P J B) (large : D P J (Fintype.card I) < (p:ℤ)^k)
    {x : I → ZMod (p^k)} (hx : Cycle B s x) (φ : ZMod (p^k) →+* ZMod p) :
    ∃ y : I → ℤ, Cycle B s y ∧ (fun i => (y i : ZMod p)) = φ ∘ x := by
  let v : I → ℤ := fun i => (x i).cast
  let A := B.submatrix s id
  have g : ∀ f, (p:ℤ)^k ∣ (v ᵥ* A) f := by
    intro f
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [A,vecMul,dotProduct,submatrix_apply,id_eq,Int.cast_sum,Int.cast_mul,v,
      ZMod.intCast_zmod_cast,hx f]
  obtain ⟨y,d,b⟩ := lift_any hp l h _ (restrict e s) large v g
  refine ⟨y,?_,?_⟩
  · intro f; simpa [vecMul,dotProduct] using congrFun d f
  · funext i
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (b i)
    rw [Int.cast_sub,sub_eq_zero] at t
    have j : ((v i : ℤ) : ZMod (p^k)) = x i := ZMod.intCast_zmod_cast _
    rw [t,Function.comp_apply,← j,map_intCast]

theorem lift_prime (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (e : Boundary P J B) (large : D P J (Fintype.card I) < (p:ℤ))
    {x : I → ZMod p} (hx : Cycle B s x) :
    ∃ y : I → ℤ, Cycle B s y ∧ (fun i => (y i : ZMod p)) = x := by
  let v : I → ℤ := fun i => (x i).cast
  let A := B.submatrix s id
  have g : ∀ f, (p:ℤ)^1 ∣ (v ᵥ* A) f := by
    intro f
    rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [A,vecMul,dotProduct,submatrix_apply,id_eq,Int.cast_sum,Int.cast_mul,v,
      ZMod.intCast_zmod_cast,hx f]
  obtain ⟨y,d,b⟩ := lift_any hp l h _ (restrict e s) (by rwa [pow_one]) v g
  refine ⟨y,?_,?_⟩
  · intro f; simpa [vecMul,dotProduct] using congrFun d f
  · funext i
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (b i)
    rw [Int.cast_sub,sub_eq_zero] at t
    exact t.trans (ZMod.intCast_zmod_cast _)

end BoundaryMinors
