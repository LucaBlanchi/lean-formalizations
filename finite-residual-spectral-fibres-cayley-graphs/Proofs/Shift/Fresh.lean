module
public import Proofs.Shift.Content

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

theorem congruence {p k : ℕ} (h : p.Coprime k) (v : Plane) :
    ∃ t : Plane, p ∣ gcd (k • t + v) := by
  have he := Nat.gcd_eq_gcd_ab p k
  rw [h,Nat.cast_one] at he
  refine ⟨-(p.gcdB k • v),(dvd_gcd _ _).mpr ⟨p.gcdA k • v,?_⟩⟩
  have hv := congrArg (fun z : ℤ => z • v) he
  rw [one_smul,add_smul,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at hv
  rw [smul_neg]
  exact neg_add_eq_iff_eq_add.mpr (hv.trans (add_comm _ _))

theorem fresh (E : Finset Plane) (k : ℕ) (hk : 0 < k) (b : ℕ) :
    ∃ t : Plane, ∀ v ∈ E, ∃ p : ℕ, b < p ∧ p.Coprime k ∧ p ∣ gcd (k • t+v) ∧
      ∀ w ∈ E, p ∣ gcd (k • t+w) → v = w := by
  let N := b + ∑ v ∈ E, ∑ w ∈ E, gcd (v-w)
  have aux (F : Finset Plane) :
      ∃ (x : Plane) (d : ℕ), 0 < d ∧ ∀ z : Plane, ∀ v ∈ F, ∃ p : ℕ,
        N < p ∧ p.Coprime k ∧ p ∣ gcd (k • (x + d • z) + v) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,1,by simp⟩
    | @insert v S _ ih =>
      obtain ⟨x,d,hd,H⟩ := ih
      obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (N+k*d+1)
      have hc := Nat.coprime_of_lt_prime (Nat.mul_pos hk hd).ne' (by omega : k*d < p) hp
      obtain ⟨a,ha⟩ := congruence hc (k • x+v)
      refine ⟨x + d • a,d*p,Nat.mul_pos hd hp.pos,fun z w hw => ?_⟩
      rw [mul_smul,add_assoc,← smul_add]
      rcases mem_insert.mp hw with rfl|hs
      · refine ⟨p,by omega,hc.of_dvd_right (dvd_mul_right _ _),?_⟩
        convert gcd_lift _ ((k*d) • z) ha using 2
        rw [smul_add,← mul_smul,smul_add,smul_comm (k*d) p];abel
      exact H _ _ hs
  obtain ⟨x,d,_,hx⟩ := aux E
  refine ⟨x + d • (0:Plane),fun v hv => ?_⟩
  obtain ⟨p,hp,hk',h⟩ := hx 0 v hv
  refine ⟨p,by unfold N at hp;omega,hk',h,fun w hw hw' => ?_⟩
  have hj := gcd_diff h hw'
  rw [add_sub_add_left_eq_sub] at hj
  have hle : gcd (v-w) ≤ N := by
    refine le_trans (single_le_sum (f:=fun a => gcd (v-a)) (fun _ _ => Nat.zero_le _) hw) ?_
    exact le_trans (single_le_sum (f:=fun a => ∑ u ∈ E, gcd (a-u)) (fun _ _ => Nat.zero_le _) hv)
      (Nat.le_add_left _ _)
  by_contra hn
  exact hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (fun e =>
    hn (sub_eq_zero.mp ((gcd_zero _).mp e)))) hj).trans hle)

end FiniteResidual.Shift
