module

public import Proofs.Center
public import Proofs.Norm

@[expose] public section

open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {p : ℕ} [Fact p.Prime] {m n d : ℕ}

theorem padic_step (φ : ℤ_[p] →+* R) (N : RingSeminorm R) (hN : ∀ x, N (φ x) = ‖x‖)
    (A : X.Subcomplex) (α : homology R A m) (β : homology R A (m-d))
    (hd : 0 < d) (he : d % 2 = 0) (h : d ≤ m) (a : cocycles ℤ_[p] X d) (b : cocycles R X d)
    (hb : ∀ x, b.val x = φ (a.val x)) (hf : cap A (representative A α) d b = β.val) :
    ((p:ℝ)+1) * measuredVolume N A β ≤ (p:ℝ) * measuredVolume N A α := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← div_le_iff₀' hp]
  refine le_csInf ⟨_, representative A α, (represents A α).1, (represents A α).2, rfl⟩ ?_
  rintro _ ⟨c, hc, hh, rfl⟩
  rw [div_le_iff₀' hp]
  obtain ⟨t,ht⟩ := center (relativeSupport A c) (fun x => a.val (front d x))
    (fun x => N (c x)) (fun x => apply_nonneg _ _)
  obtain ⟨b',heq,hs⟩ := subtract_constant A c hc d hd he h b (φ t)
  rw [← cap_congr A c _ (hh.trans (represents A α).2.symm) d h] at hf
  have hu := cap_mass N A c b' β (heq.trans hf)
  simp only [hs, hb, ← map_sub, hN] at hu
  exact (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (p:ℝ)+1)).trans ht

theorem padic_bound (φ : ℤ_[p] →+* R) (N : RingSeminorm R) (hN : ∀ x, N (φ x) = ‖x‖)
    (A : X.Subcomplex) (s : ℕ) (α : homology R A m) (γ : homology R A n)
    (path : PadicPath φ A s α γ) :
    ((p:ℝ)+1) ^ s * measuredVolume N A γ ≤ (p:ℝ) ^ s * measuredVolume N A α := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction path with
  | nil => simp
  | @cons s m n d α β γ hd he h a b hb hf _ ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ (p:ℝ)+1)) ?_
    rw [← mul_assoc, mul_comm ((p:ℝ)+1), mul_assoc, pow_succ (p:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (padic_step φ N hN A α β hd he h a b hb hf)
      (pow_nonneg hp.le _)

theorem to_padic_path (A : X.Subcomplex) (s : ℕ) (α : homology ℤ_[p] A m)
    (γ : homology ℤ_[p] A n) (path : CapPath ℤ_[p] A s α γ) :
    PadicPath (RingHom.id ℤ_[p]) A s α γ := by
  induction path with
  | nil => exact .nil _
  | cons hd he h a hf _ ih => exact .cons hd he h a a (fun _ => rfl) hf ih

end
end CapVolume
