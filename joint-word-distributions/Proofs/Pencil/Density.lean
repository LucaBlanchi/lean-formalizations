module
public import Proofs.Pencil.Orbit
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

open Finset

theorem loss (q a d : ℕ) (h : 2 ≤ q) :
    a^d * a * (q-1) ≤ (∏ i ∈ range d, (a - q^i)) * a * (q-1) + a^d * q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let P := ∏ i ∈ range d, (a - q^i)
    have hP : P ≤ a^d := by
      simpa using prod_le_prod (s := range d) (f := fun i => a - q^i)
        (g := fun _ => a) (fun i _ => Nat.sub_le _ _)
    rw [prod_range_succ,pow_succ,pow_succ]
    have he : q = q-1+1 := by omega
    calc
      _ ≤ (P*a*(q-1) + a^d*q^d)*a := by simpa [P,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right a ih
      _ ≤ (P*((a-q^d)+q^d)*(q-1) + a^d*q^d)*a := by gcongr; omega
      _ = P*(a-q^d)*a*(q-1)+P*q^d*(q-1)*a+a^d*q^d*a := by ring
      _ ≤ P*(a-q^d)*a*(q-1)+a^d*q^d*(q-1)*a+a^d*q^d*a := by gcongr
      _ = _ := by conv_rhs => rhs; rhs; rhs; rw [he]
                  unfold P; ring

theorem twice_choose (n : ℕ) : n.choose 2 * 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem pair_size (K : Type) [Field K] [Finite K] (r : ℕ) :
    Nat.card (Pair K r) = (Nat.card K ^ (2*r+1)) ^ (2*r) := by
  rw [Nat.card_prod,form_card K _ _ (space_dim K r),← sq,← pow_mul,← pow_mul]
  congr 1
  have := twice_choose (2*r+1)
  nlinarith

theorem density [Finite K] :
    let q := Nat.card K
    let M := Nat.card (Pair K r)
    let R := Nat.card {p : Pair K r // Regular p}
    M*q*(q-1) ≤ R*q*(q-1)+M := by
  intro q M R
  have hq : 2 ≤ q := by
    let := Fintype.ofFinite K
    unfold q; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h := orbit_bound (K := K) (r := r)
  rw [card_aut K _ _ (space_dim K r),Fin.prod_univ_castSucc] at h
  simp only [Fin.val_castSucc,Fin.val_last] at h
  rw [Fin.prod_univ_eq_prod_range (fun i => (Nat.card K)^(2*r+1) - Nat.card K^i)] at h
  have hq0 : 0 < q := by omega
  have hq1 : 0 < q-1 := by omega
  have he : q^(2*r+1) - q^(2*r) = (q-1)*q^(2*r) := by
    rw [pow_succ',Nat.sub_mul,one_mul]
  rw [he] at h
  have hp := (Nat.mul_le_mul_right_iff (show 0 < (q-1)*q^(2*r) by positivity)).mp h
  apply (Nat.mul_le_mul_right_iff (show 0 < q^(2*r) by positivity)).mp
  have hi := loss q (q^(2*r+1)) (2*r) hq
  rw [← pair_size K r] at hi
  have hl := hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)) _)
  rw [pow_succ q (2*r)] at hl
  unfold M R q
  convert hl using 1 <;> ring

end WordTests.Pencil
