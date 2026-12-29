module

public import Proofs.Cycle

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {K : Type} [Field K]
variable {p N : ℕ} [hp : Fact p.Prime] {ζ : K}

theorem lamp_order {n : ℕ} (hζ : IsPrimitiveRoot ζ (p^n)) (u : ℕ) :
    IsPrimitiveRoot (ζ^(1+p^2*u)) (p^n) := by
  apply hζ.pow_of_coprime
  have e : Nat.Coprime p (1+p^2*u) := by
    rw [hp.out.coprime_iff_not_dvd]
    intro h
    have d : p ∣ p^2*u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    exact hp.out.not_dvd_one ((Nat.dvd_add_left d).mp h)
  exact (e.pow_left n).symm


theorem lamp_inverse [NeZero (N : K)] {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ (p^n)) (hN : p^n ∣ N) :
    (lamp N p ζ-1) * invOn N (lamp N p ζ) = 1 := by
  have hpN : lamp N p ζ ^ N=1 := by
    apply LinearMap.ext
    intro x
    funext j
    rw [lamp_pow,(hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left hN _),one_mul]
    rfl
  rw [inverse_eq hpN]
  suffices cyc N (lamp N p ζ)=0 by rw [this,sub_zero]
  apply LinearMap.ext
  intro x
  funext j
  have hr := lamp_order hζ j.val
  have hg := mul_geom_sum (ζ^(1+p^2*j.val)) N
  rw [(hr.pow_eq_one_iff_dvd N).mpr hN, sub_self] at hg
  have hz := (mul_eq_zero.mp hg).resolve_left
    (sub_ne_zero.mpr (hr.ne_one (Nat.one_lt_pow hn.ne' hp.out.one_lt)))
  simp only [cyc,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
    lamp_pow,Pi.zero_apply,LinearMap.zero_apply]
  simp_rw [mul_comm _ (1+p^2*j.val),pow_mul ζ (1+p^2*j.val),← sum_mul,hz,zero_mul,smul_zero]

end PadicBetti.Affine
