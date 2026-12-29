module

public import Proofs.Evaluate
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section

namespace PadicBetti.Weyl

open Classical

variable {K : Type} [Field K] (T : ℕ)

def diag (ξ : K) : Module.End K (ZMod T → K) where
  toFun x i := ξ ^ i.val * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

def shift (μ : K) : Module.End K (ZMod T → K) where
  toFun x i := μ * x (i-1)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

def proj : Module.End K (ZMod T → K) where
  toFun x i := if i=0 then x i else 0
  map_add' x y := by ext i; by_cases h : i=0 <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i=0 <;> simp [h]

theorem shift_pow (μ : K) (j : ℕ) (x : ZMod T → K) (i : ZMod T) :
    (shift T μ ^ j) x i = μ ^ j * x (i - j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    change μ * (shift T μ ^ j) x (i-1) = _
    rw [ih, pow_succ', Nat.cast_succ,← mul_assoc, sub_sub, add_comm (1 : ZMod T)]

variable {T} [NeZero T] {ξ μ η : K}

theorem phase_identity (hξ : IsPrimitiveRoot ξ T) (j : ℕ) (i : ZMod T) :
    ξ ^ i.val = ξ^j * ξ^(i-j).val := by
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ hξ.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  abel

theorem relations (hξ : IsPrimitiveRoot ξ T) (hμ : μ ^ T = η) :
    Relations T η (diag T ξ) (shift T μ) (proj T) where
  hp x := by ext i; by_cases e : i = 0 <;> simp [proj,diag,e]
  ph x := by ext i; by_cases e : i = 0 <;> simp [proj,diag,e]
  periodic x := by ext i; simp [shift_pow,hμ]
  phase j hj hj' := by
    refine ⟨1,ξ^j,?_,?_⟩
    · rw [Ne, hξ.pow_eq_one_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt hj hj'
    · intro x
      ext i
      rw [pow_one]
      change ξ^i.val * ((shift T μ ^ j) x i) = ξ^j * ((shift T μ ^ j) (diag T ξ x) i)
      rw [shift_pow,shift_pow,phase_identity hξ j i]
      change _ = ξ^j * (μ^j * (ξ^(i-j).val * x (i-j)))
      ring

theorem projection_fixed (hξ : IsPrimitiveRoot ξ T) (x : ZMod T → K) :
    diag T ξ x = x ↔ proj T x = x := by
  constructor
  · intro h
    ext i
    by_cases hi : i = 0
    · simp [proj,hi]
    have he : ξ^i.val * x i = x i := congrFun h i
    have hne : ξ^i.val ≠ 1 := by
      rw [Ne,hξ.pow_eq_one_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero i).mp hi))
        (ZMod.val_lt i)
    simp [proj, hi, (mul_eq_zero.mp (show (ξ^i.val-1) * x i = 0 by
      rw [sub_mul, one_mul, he,sub_self])).resolve_left (sub_ne_zero.mpr hne)]
  · intro h
    rw [← h]
    ext i
    by_cases e : i = 0 <;> simp [proj,diag,e]

theorem characteristic_ne {q p : ℕ} (K : Type) [Field K] [CharP K q] (hp : p.Prime)
    (hq : GoodChar p q) : (p : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K q]
  rcases hq with rfl|⟨he,h⟩
  · simpa using hp.ne_zero
  · exact fun h' => h ((Nat.prime_dvd_prime_iff_eq he hp).mp h')

theorem model (p q k s : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharP K q]
    (hp : p.Prime) (hq : GoodChar p q) :
    ∃ (η : K) (h a P : Module.End K (ZMod (p^k) → K)),
      IsPrimitiveRoot η (p^s) ∧ Relations (p^k) η h a P ∧
      (∀ x, h x = x ↔ P x = x) ∧ (∃ x, x ≠ 0 ∧ P x = x) := by
  have : NeZero (p : K) := ⟨characteristic_ne K hp hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p^k)
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p^s)
  obtain ⟨μ,hμ⟩ := IsAlgClosed.exists_pow_nat_eq η (Nat.pow_pos (n := k) hp.pos)
  refine ⟨η,diag _ ξ,shift _ μ,proj _,hη,relations hξ hμ,projection_fixed hξ,
    (fun i => if i=0 then 1 else 0),?_,?_⟩
  · intro h
    simpa using congrFun h 0
  · ext i; simp [proj]

end PadicBetti.Weyl
