module

public import Proofs.Residues
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public noncomputable section

namespace PadicBetti

open Classical MvPolynomial

/-- Each coordinate receives infinitely many isolated increments. Other
increments are allowed to affect several coordinates. -/
def Visits {ι : Type} (F : ι → ℕ → Prop) : Prop :=
  ∀ (i : ι) (N : ℕ), ∃ n ≥ N, ∀ j, F j n ↔ j = i

namespace Lacunary

variable {ι : Type} {p : ℕ} [hp : Fact p.Prime] {A : ℕ → ℕ} {c : ℤ} {F : ι → ℕ → Prop}
variable (hA : Sparse A) (hc : c ≠ 0) (hF : Visits F)

theorem eventual_vanishing (P : MvPolynomial ι ℤ)
    (e : aeval (fun i => digits p hA.1 c (F i)) P = 0) :
    ∃ N, ∀ n ≥ N, eval (fun i => trunc p A c (F i) n) P = 0 := by
  obtain ⟨N,h⟩ := eventually_small hp.out.one_lt hA c F P
  refine ⟨N, fun n hn => Int.eq_zero_of_abs_lt_dvd ?_ (h n hn)⟩
  have he := eval_residue (p := p) hA.1 c F n P
  rw [e,map_zero,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] at he
  exact he

include hc hF in
theorem derivative_vanishes (P : MvPolynomial ι ℤ)
    (e : aeval (fun i => digits p hA.1 c (F i)) P = 0) (i : ι) :
    aeval (fun j => digits p hA.1 c (F j)) (pderiv i P) = 0 := by
  obtain ⟨N,h⟩ := eventual_vanishing hA P e
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨n,hn,hv⟩ := hF i (max k N)
  have hkn : k ≤ A n := le_trans (by omega : k ≤ n) (hA.1.id_le n)
  have step (j : ι) :
      trunc p A c (F j) (n+1) = trunc p A c (F j) n +
        if j = i then c * (p : ℤ)^A n else 0 := by
    rw [trunc, hv]
  have dvd := jump_divides step
    (mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)))
    (h n (by omega)) (h (n+1) (by omega))
  have dvd' := dvd_trans (dvd_mul_left _ c) dvd
  rw [← PadicInt.cast_toZModPow k (A n) hkn,eval_residue]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at dvd'
  rw [dvd',map_zero,ZMod.cast_zero]

include hc hF in
theorem independence_int : AlgebraicIndependent ℤ (fun i => digits p hA.1 c (F i)) := by
  rw [algebraicIndependent_iff]
  intro P
  induction P using WellFounded.induction (measure (fun Q : MvPolynomial ι ℤ => Q.totalDegree)).wf with
  | h P ih =>
    intro he
    have e : P = C (P.coeff 0) := by
      by_cases h : P.totalDegree = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp h
      · exact constant_of_no_derivatives P fun i =>
          ih _ (derivative_smaller P i (Nat.pos_of_ne_zero h))
            (derivative_vanishes hA hc hF P he i)
    rw [e] at he
    have eq : P.coeff 0 = 0 := by simpa using he
    rw [e,eq,map_zero]

include hc hF in
theorem independence : AlgebraicIndependent ℚ
    (fun i => (digits p hA.1 c (F i) : ℚ_[p])) := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h : AlgebraicIndependent ℤ (fun i => (digits p hA.1 c (F i) : ℚ_[p])) := by
    exact (independence_int (p := p) hA hc hF).map'
      (f := IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]) (fun x y h => PadicInt.ext h)
  exact h.extendScalars _

end Lacunary
end PadicBetti
