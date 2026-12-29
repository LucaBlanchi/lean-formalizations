module

public import Proofs.Evaluate
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

abbrev Fibre (N : ℕ) (K : Type) := ZMod N → K

variable (N : ℕ) [NeZero N] (K : Type) [Field K]

def rotate : Module.End K (Fibre N K) where
  toFun x i := x (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def average : Module.End K (Fibre N K) where
  toFun x _ := (N : K)⁻¹ * ∑ i, x i
  map_add' x y := by ext; simp [sum_add_distrib, mul_add]
  map_smul' c x := by ext; simp [← mul_sum]; ring

variable {K}

omit [NeZero N] in
def lamp (p : ℕ) (ζ : K) : Module.End K (Fibre N K) where
  toFun x i := ζ^(1+p^2*i.val) * x i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

variable {N}

omit [NeZero N] in
theorem lamp_pow (p : ℕ) (ζ : K) (j : ℕ) (x : Fibre N K) (i : ZMod N) :
    (lamp N p ζ ^ j) x i = ζ^(j*(1+p^2*i.val)) * x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ζ^(1+p^2*i.val) * ((lamp N p ζ ^ j) x i) = _
    rw [ih,← mul_assoc,← pow_add,Nat.succ_mul,add_comm]

theorem average_const [NeZero (N : K)] (x : K) :
    average N K (fun _ => x) = fun _ => x := by
  ext i
  simp [average,ZMod.card,← mul_assoc,inv_mul_cancel₀ (NeZero.ne (N : K))]

theorem average_invariant (x : Fibre N K) (z : ZMod N) :
    average N K (fun i => x (i+z)) = average N K x := by
  have he : ∑ i, x (i+z) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight z) x
  ext i
  exact congrArg ((N : K)⁻¹ * ·) he

theorem lamp_relations {p k : ℕ} [hp : Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^2 * p^k)) (hN : p^k ∣ N) :
    Relations (p^k) (ζ^(p^k)) (rotate N K) (lamp N p ζ) (average N K) where
  hp _ := rfl
  ph x := average_invariant x 1
  periodic x := by
    ext i
    rw [lamp_pow, Nat.mul_add, Nat.mul_one, pow_add]
    rw [show p^k * (p^2*i.val) = (p^2*p^k) * i.val by ring,pow_mul,hζ.pow_eq_one,one_pow,mul_one]
    rfl
  phase j hj hj' := by
    have hr : IsPrimitiveRoot (ζ^(p^2)) (p^k) := by
      simpa only [Nat.mul_div_cancel_left _ (Nat.pow_pos hp.out.pos)] using
        hζ.pow_of_dvd (show p^2 ≠ 0 from (Nat.pow_pos hp.out.pos).ne') (dvd_mul_right _ _)
    refine ⟨1,(ζ^(p^2))^j, ?_, ?_⟩
    · rw [Ne, hr.pow_eq_one_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt hj hj'
    · intro x
      ext i
      rw [pow_one]
      change (lamp N p ζ ^ j) x (i+1) = (ζ^(p^2))^j * ((lamp N p ζ ^ j) (rotate N K x) i)
      rw [lamp_pow,lamp_pow,← mul_assoc,← pow_mul,← pow_add]
      have he : (ζ^(p^2))^(i+1).val = (ζ^(p^2))^(i.val+1) := by
        apply pow_eq_pow_of_modEq _ ((hr.pow_eq_one_iff_dvd N).mpr hN)
        rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val,Nat.cast_one]
      rw [show p^2*j+j*(1+p^2*i.val) = j*(1+p^2*(i.val+1)) by ring]
      rw [mul_comm j, mul_comm j, pow_mul,pow_mul ζ (1+_),pow_add ζ 1,pow_add ζ 1,
        pow_mul ζ (p^2),pow_mul ζ (p^2),he]
      rfl

end PadicBetti.Affine
