module

public import Proofs.Grid
public import Mathlib.NumberTheory.Multiplicity

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime]

def orbit (p M n : ℕ) : ZMod (p^M) :=
  ∑ i ∈ range n, ((p : ZMod (p^M))^2 + 1)^i

theorem lte (n : ℕ) :
    emultiplicity (p:ℤ) (((p:ℤ)^2 + 1)^n - 1) =
      emultiplicity (p:ℤ) ((p:ℤ)^2) + emultiplicity p n := by
  rcases hp.out.eq_two_or_odd with e|h
  · subst p
    have e := Int.two_pow_sub_pow' (x := (2:ℤ)^2+1) (y := 1) n (by decide) (by decide)
    rw [← Int.natCast_emultiplicity 2 n]
    simpa only [one_pow,add_sub_cancel_right,Nat.cast_ofNat] using e
  · have d : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ (by decide)
    have h' : ¬ (p:ℤ) ∣ (p:ℤ)^2+1 := by
      rw [dvd_add_right d]
      exact fun he => (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (isUnit_iff_dvd_one.mpr he)
    simpa only [one_pow,add_sub_cancel_right] using
      Int.emultiplicity_pow_sub_pow hp.out (Nat.odd_iff.mpr h) (x := (p:ℤ)^2+1) (y := 1)
        (by rwa [add_sub_cancel_right]) h' n

theorem orbit_zero (n : ℕ) : orbit p M n = 0 ↔ p^M ∣ n := by
  let t := ∑ i ∈ range n, ((p:ℤ)^2+1)^i
  have he : emultiplicity (p:ℤ) t = emultiplicity p n := by
    have e := lte (p := p) n
    have h := mul_geom_sum ((p:ℤ)^2+1) n
    rw [add_sub_cancel_right] at h
    rw [← h,emultiplicity_mul (Nat.prime_iff_prime_int.mp hp.out)] at e
    apply ENat.add_right_injective_of_ne_top _ e
    rw [emultiplicity_pow_self_of_prime (Nat.prime_iff_prime_int.mp hp.out)]
    exact ENat.natCast_ne_top _
  have hx : (t : ZMod (p^M)) = orbit p M n := by simp [t,orbit]
  rw [← hx,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_dvd_iff_le_emultiplicity,he,
    pow_dvd_iff_le_emultiplicity]

omit hp in
theorem orbit_add (a b : ℕ) :
    orbit p M (a+b) = orbit p M a + ((p:ZMod (p^M))^2+1)^a * orbit p M b := by
  unfold orbit
  rw [sum_range_add,mul_sum]
  simp_rw [pow_add]

omit hp in
theorem shape (n : ℕ) :
    1 + (p:ZMod (p^M))^2 * orbit p M n = ((p:ZMod (p^M))^2+1)^n := by
  rw [orbit,add_comm,mul_comm,geom_sum_mul_add]

theorem isUnit_shape (x : ZMod (p^M)) :
    IsUnit (1 + (p:ZMod (p^M))^2 * x) := by
  have e : Nat.Coprime p (1+p^2*x.val) := by
    rw [hp.out.coprime_iff_not_dvd]
    intro h
    have d : p ∣ p^2*x.val := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact hp.out.not_dvd_one ((Nat.dvd_add_left d).mp h)
  simpa using (ZMod.isUnit_iff_coprime _ (p^M)).mpr (e.pow_left M).symm

theorem orbit_eq (x y : ℕ) :
    orbit p M x = orbit p M y ↔ x ≡ y [MOD p^M] := by
  wlog h : x ≤ y generalizing x y
  · rw [eq_comm,Nat.ModEq.comm]
    exact this y x (le_of_not_ge h)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  have hu := isUnit_shape (orbit p M x)
  rw [orbit_add,← shape,eq_comm,add_eq_left,← mul_zero (1+(p:ZMod (p^M))^2*orbit p M x),hu.mul_right_inj,orbit_zero,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_add, eq_comm, add_eq_left,
    ZMod.natCast_eq_zero_iff]

theorem orbit_bijective :
    Function.Bijective (fun i : Fin (p^M) => orbit p M i.val) := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,ZMod.card]
  refine ⟨?_,rfl⟩
  intro i j h
  apply Fin.ext
  simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using
    (orbit_eq i.val j.val).mp h

end PadicBetti.Affine
