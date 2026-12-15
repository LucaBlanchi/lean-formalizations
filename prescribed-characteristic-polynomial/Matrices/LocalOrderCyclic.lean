module

public import Matrices.LocalOrderBlocks
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

private def unitAut {n : ℕ} (u : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := u.val * x
  invFun x := u.inv * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _

private theorem unitAut_injective {n : ℕ} : Function.Injective (unitAut (n := n)) := by
  intro u v h
  have he : u.val * 1 = v.val * 1 := DFunLike.congr_fun h 1
  exact Units.ext (by simpa using he)

theorem autBound_zmod {p : ℕ} (hp : p.Prime) (e : ℕ) :
    AutBound (ZMod (p^e)) 2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let n := p^e
  have hj : Function.Injective (fun f : ZMod n →+ ZMod n => f 1) := by
    intro f g h
    change f 1 = g 1 at h
    ext x
    have he : x.val • (1 : ZMod n) = x := by simp [nsmul_eq_mul]
    rw [← he,map_nsmul,map_nsmul,h]
  refine (Nat.card_le_card_of_injective _ hj).trans (le_trans ?_
    (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective _ unitAut_injective)))
  rw [Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  unfold n
  cases e with
  | zero => simp
  | succ e =>
    rw [Nat.totient_prime_pow_succ hp,pow_succ,← mul_assoc,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

theorem AutBound.pull {M N : Type} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N)
    {c : ℕ} (h : AutBound N c) : AutBound M c := by
  let z : (M ≃+ M) ≃ (N ≃+ N) :=
    { toFun := fun f => e.symm.trans (f.trans e)
      invFun := fun f => e.trans (f.trans e.symm)
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp }
  let u : (M →+ M) ≃ (N →+ N) :=
    (e.addMonoidHomCongrLeftEquiv (N := M)).trans e.addMonoidHomCongrRightEquiv
  unfold AutBound
  rw [Nat.card_congr u,Nat.card_congr z]
  exact h

theorem autBound_pi {d : ℕ} {p : ℕ} (hp : p.Prime) (e : Fin d → ℕ) :
    AutBound (∀ i, ZMod (p^e i)) (2^d) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  induction d with
  | zero =>
    let M := ∀ i,ZMod (p^e i)
    let : Unique (M →+ M) := uniqueOfSubsingleton 0
    let : Unique (M ≃+ M) := uniqueOfSubsingleton (AddEquiv.refl M)
    change Nat.card (M →+ M) ≤ 2^0 * Nat.card (M ≃+ M)
    simp
  | succ d ih =>
    let g : (∀ i,ZMod (p^e i)) ≃+ (ZMod (p^e 0) × (∀ i : Fin d,ZMod (p^e i.succ))) :=
      { (Fin.consEquiv (fun i => ZMod (p^e i))).symm with
        map_add' := fun _ _ => rfl }
    rw [pow_succ']
    exact AutBound.pull g ((autBound_zmod hp (e 0)).prod (ih (fun i => e i.succ)))

end
end Matrices.LocalOrder
