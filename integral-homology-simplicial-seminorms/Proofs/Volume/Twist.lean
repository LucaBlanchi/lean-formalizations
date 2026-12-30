module
public import Proofs.Volume.Holonomy

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma twist_a (p : Point) : T (A p) = (ρ fa) (T p) := by
  apply Prod.ext <;> simp [fa,T,A,R,mat]
  · linear_combination ((3+9*η)*p.1-7*η*p.2)*eta_sq
  · linear_combination ((4-η)*p.1+(-1-η)*p.2)*eta_sq

lemma twist_b (p : Point) : T (R p) = (ρ fb) (T p) := by
  apply Prod.ext <;> simp [fb,T,A,R,mat]
  · linear_combination (p.1+p.2)*eta_sq
  · linear_combination (-2*p.1+2*p.2)*eta_sq

lemma twist (x : F) (p : Point) : T (ρ x p) = ρ (φ x) (T p) := by
  induction x using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i =>
    cases i
    · change T (ρ a p) = ρ (φ a) (T p)
      rw [ρa,φa,twist_a]
    · change T (ρ b p) = ρ (φ b) (T p)
      rw [ρb,φb,twist_b]
  | inv_of i ih =>
    rw [map_inv,map_inv,map_inv]
    apply (ρ (φ (FreeGroup.of i))).injective
    simp [← ih]
  | mul x y hx hy => simp [hx,hy]

lemma rho_det (x : F) (p r : Point) : det (ρ x p) (ρ x r) = det p r := by
  induction x using FreeGroup.induction_on generalizing p r with
  | one => simp
  | of i =>
    cases i <;> simp [ρ,A,R,mat_det]
  | inv_of i ih =>
    simpa using (ih (ρ (FreeGroup.of i)⁻¹ p) (ρ (FreeGroup.of i)⁻¹ r)).symm
  | mul x y hx hy => simp [hx,hy]

end ZeroSeminorm.Vol
