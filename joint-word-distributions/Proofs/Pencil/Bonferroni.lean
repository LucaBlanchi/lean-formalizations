module
public import Proofs.Pencil.Incidence
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

open Finset

theorem pair_losses [Finite K] (r : ℕ) :
    let q := Nat.card K
    let D := defective K (Space K r)
    let U := Nat.card (Form K (Space K r))
    let B := num (fun z : Pair K r => ¬ Regular z)
    let E := num (missed (K := K) (r := r))
    D * U ≤ B ∧ q * (D * U) + E ≤ B + q^2 * D^2 := by
  intro q D U B E
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (Pair K r)
  constructor
  · rw [show D*U = _ from (lineHit_count (r := r) (0 : K)).symm]
    exact num_mono (fun _ hz h => hz (h.small 0))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => point_count (K := K) (r := r) z)
  rw [sum_add_distrib,sum_add_distrib,sum_comm,sum_flag,sum_flag] at h
  have he (t : K) : ∑ z : Pair K r, flag (lineHit t z) = D * U := by
    rw [sum_flag]; exact lineHit_count _
  simp only [he,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at h
  apply h.trans
  apply Nat.add_le_add_left
  rw [sum_comm]
  have hs (s : K) : ∑ z : Pair K r, ∑ t, flag (twice s t z) ≤ q * D^2 := by
    rw [sum_comm]
    simp_rw [sum_flag]
    simpa [q,D,Nat.card_eq_fintype_card] using
      Finset.sum_le_sum (s := univ) (fun t _ => twice_count (r := r) s t)
  simpa [q,Nat.card_eq_fintype_card,sq,mul_assoc] using
    Finset.sum_le_sum (s := univ) (fun s _ => hs s)


theorem loss_arithmetic {q d U B D E : ℕ} (h : 4 ≤ q) (hu : 0 < U)
    (hb : B*q*(q-1) ≤ U^2)
    (hd : (q-d)*U ≤ q^4*D)
    (h1 : D * U ≤ B) (h2 : q * (D * U) + E ≤ B + q^2 * D^2) :
    q^3*D ≤ 4*U ∧ q^3*E ≤ (d+10)*U^2 := by
  have he : B*q^2 ≤ U^2 + B*q := by
    have := Nat.sub_add_cancel (show 1 ≤ q by omega)
    nlinarith only [hb,congrArg (fun z => B*q*z) this]
  have hb2 : B*q^2 ≤ 2*U^2 := by
    nlinarith only [he,Nat.mul_le_mul_left (B*q) (show 2 ≤ q by omega)]
  have hb3 : B*q^3 ≤ (q+2)*U^2 := by
    nlinarith only [Nat.mul_le_mul_right q he,hb2]
  have hd2 : q^2 * D ≤ 2*U := by
    apply (Nat.mul_le_mul_right_iff hu).mp
    nlinarith only [Nat.mul_le_mul_right (q^2) h1,hb2]
  have h3 : q^3*D ≤ 4*U := by
    apply (Nat.mul_le_mul_right_iff hu).mp
    have hl : q*(D*U) ≤ B+2*(D*U) := by
      nlinarith only [h2,Nat.zero_le E,Nat.mul_le_mul_right D hd2]
    have hi : q*(D*U) ≤ 2*B := by nlinarith only [hl,Nat.mul_le_mul_right (D*U) h]
    nlinarith only [Nat.mul_le_mul_left (q^2) hi,hb2]
  refine ⟨h3,?_⟩
  have hx : q*U ≤ q^4*D + d*U := by
    nlinarith only [hd,Nat.mul_le_mul_right U (show q ≤ q-d+d by omega)]
  have hy : q^5*D^2 ≤ 8*U^2 := by nlinarith only [Nat.mul_le_mul hd2 h3]
  nlinarith only [Nat.mul_le_mul_right (q^3) h2,hy,hb3,Nat.mul_le_mul_right U hx]

theorem losses [Finite K] (hr : 1 ≤ r) (hq : 4 ≤ Nat.card K) :
    let q := Nat.card K
    let U := Nat.card (Form K (Space K r))
    q^3 * defective K (Space K r) ≤ 4*U ∧
    q^3 * num (missed (K := K) (r := r)) ≤ (2*r-2+10)*U^2 := by
  intro q U
  have ⟨h1,h2⟩ := pair_losses (K := K) r
  refine loss_arithmetic hq Nat.card_pos ?_ (defect_lower hr) h1 h2
  have h := density (K := K) (r := r)
  change Nat.card (Pair K r) * q * (q-1) ≤ num (Regular (K := K) (r := r)) * q * (q-1) + Nat.card (Pair K r) at h
  rw [← num_all (Regular (K := K) (r := r))] at h
  unfold U
  rw [sq,← Nat.card_prod,← num_all (Regular (K := K) (r := r))]
  nlinarith only [h]

end WordTests.Pencil
