module

public import Proofs.SevenRep

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

abbrev odd : ℕ := 105
abbrev q : ℕ := 2 * odd

structure Localized {A : Type} [CommGroup A] (j : RankFour →* A) : Prop where
  inj : Function.Injective j
  clear (a : A) : ∃ n : ℕ, ∃ x, a ^ (q ^ n) = j x
  roots : Function.Surjective (fun a : A => a ^ q)

open ProfiniteFibres.Affine

lemma q_ne : q ≠ 0 := by decide
lemma power_ne (n : ℕ) : q ^ n ≠ 0 := pow_ne_zero _ q_ne

abbrev Ambient := Multiplicative (Four → ℚ)

def integral : RankFour →* Ambient where
  toFun x := .ofAdd fun i => (vector x i : ℚ)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i; cases i <;> simp [vector]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i; cases i <;> simp [vector]

lemma integral_inj : Function.Injective integral := by
  intro x y he
  apply column_inj
  ext i j
  exact Int.cast_injective (α:=ℚ) (congrArg (fun z : Ambient => z.toAdd i) he)

variable {A : Type} [CommGroup A] {j : RankFour →* A} {a : A} {n : ℕ} {x : RankFour}

lemma higher (h : a ^ (q ^ n) = j x) {m : ℕ} (hm : n ≤ m) :
    a ^ (q ^ m) = j (x ^ (q ^ (m - n))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_mul,h,map_pow,Nat.add_sub_cancel_left]

def localized : Subgroup Ambient where
  carrier := {a | ∃ n : ℕ, ∃ x, a ^ (q ^ n) = integral x}
  one_mem' := ⟨0,1,by simp⟩
  mul_mem' := by
    rintro a b ⟨i,x,hx⟩ ⟨k,y,hy⟩
    refine ⟨max i k, x ^ (q ^ (max i k - i)) * y ^ (q ^ (max i k - k)),?_⟩
    rw [mul_pow,higher hx (le_max_left _ _),higher hy (le_max_right _ _),← map_mul]
  inv_mem' := by
    rintro a ⟨i,x,hx⟩
    exact ⟨i,x⁻¹,by rw [inv_pow,hx,map_inv]⟩

def includeZ := integral.codRestrict localized (fun x => ⟨0,x,by simp⟩)

theorem exists_localized :
    ∃ (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A)
      (j : RankFour →* A), Localized j := by
  refine ⟨localized,inferInstance,inferInstance,includeZ,?_,?_,?_⟩
  · intro x y he; exact integral_inj (congrArg Subtype.val he)
  · rintro ⟨a,n,x,h⟩; exact ⟨n,x,Subtype.ext h⟩
  rintro ⟨a,n,x,h⟩
  let b : Ambient := .ofAdd fun i => a.toAdd i / (q:ℚ)
  have he : b ^ q = a := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [b,q,odd]
    ring
  exact ⟨⟨b,n+1,x,by rw [pow_succ',pow_mul,he,h]⟩,Subtype.ext he⟩

end ProfiniteFibres.Dilation
