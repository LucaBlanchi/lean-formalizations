module
public import Proofs.Volume.Orbit

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma at_b : P (b) = (0,η) := by
  rw [P]
  apply Prod.ext <;> simp [R,mat,o]

lemma at_ab : P (a*(b)) = (4-3*η,-η) := by
  rw [P_mul,at_b]
  apply Prod.ext <;> simp [A,mat]; ring_nf
  · linear_combination -4*eta_sq

lemma at_bab : P (b*(a*(b))) = (1,2) := by
  rw [P_mul,at_ab]
  apply Prod.ext <;> simp [R,mat] <;> ring_nf
  · linear_combination -1*eta_sq
  · linear_combination -2*eta_sq

lemma at_abab : P (a*(b*(a*(b)))) = (4-7*η,-1-η) := by
  rw [P_mul,at_bab]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf

lemma at_a : P (a) = (2+η,1-η) := by
  rw [P]
  apply Prod.ext <;> simp [A,mat,o]

lemma at_ba : P (b*(a)) = (η,η) := by
  rw [P_mul,at_a]
  apply Prod.ext <;> simp [R,mat] <;> ring_nf
  · linear_combination -1*eta_sq
  · linear_combination 2*eta_sq

lemma at_aba : P (a*(b*(a))) = (3,1-η) := by
  rw [P_mul,at_ba]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf
  · linear_combination -3*eta_sq
  · linear_combination -1*eta_sq

lemma at_baba : P (b*(a*(b*(a)))) = (η,1+η) := by
  rw [P_mul,at_aba]
  apply Prod.ext <;> simp [R,mat] <;> ring_nf
  · linear_combination -1*eta_sq
  · linear_combination 1*eta_sq

lemma at_ababa : P (a*(b*(a*(b*(a))))) = (4-4*η,-η) := by
  rw [P_mul,at_baba]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf
  · linear_combination -3*eta_sq
  · linear_combination -1*eta_sq

lemma at_B : P (b⁻¹) = (2-η,-η) := by
  rw [P]
  apply Prod.ext <;> simp [R,mat,o]

lemma at_AB : P (a⁻¹*(b⁻¹)) = (2-2*η,-η) := by
  rw [P_mul,at_B]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf
  · linear_combination -4*eta_sq
  · linear_combination -2*eta_sq

lemma at_A : P (a⁻¹) = (-1,-1+η) := by
  rw [P]
  apply Prod.ext <;> simp [A,mat,o]; ring_nf

lemma at_BA : P (b⁻¹*(a⁻¹)) = (-2+2*η,η) := by
  rw [P_mul,at_A]
  apply Prod.ext <;> simp [R,mat]; ring_nf
  · linear_combination -1*eta_sq

lemma at_ABA : P (a⁻¹*(b⁻¹*(a⁻¹))) = (-2+η,-1+η) := by
  rw [P_mul,at_BA]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf
  · linear_combination 4*eta_sq
  · linear_combination 3*eta_sq

lemma at_bA : P (b*(a⁻¹)) = (-η,-1+η) := by
  rw [P_mul,at_A]
  apply Prod.ext <;> simp [R,mat] <;> ring_nf
  · linear_combination 1*eta_sq
  · linear_combination -1*eta_sq

lemma at_abA : P (a*(b*(a⁻¹))) = (4-2*η,-η) := by
  rw [P_mul,at_bA]
  apply Prod.ext <;> simp [A,mat] <;> ring_nf
  · linear_combination -5*eta_sq
  · linear_combination 1*eta_sq

lemma at_bAB : P (b*(a⁻¹*(b⁻¹))) = (1,1-η) := by
  rw [P_mul,at_AB]
  apply Prod.ext <;> simp [R,mat] <;> ring_nf
  · linear_combination -1*eta_sq
  · linear_combination -1*eta_sq

lemma at_abAB : P (a*(b*(a⁻¹*(b⁻¹)))) = (-1,0) := by
  rw [P_mul,at_bAB]
  apply Prod.ext <;> simp [A,mat]; ring_nf
  · linear_combination 4*eta_sq

end ZeroSeminorm.Vol
