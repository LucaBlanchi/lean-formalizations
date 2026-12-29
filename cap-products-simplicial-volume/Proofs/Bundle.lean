module

public import Proofs.BundleRank

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem shifted_sum (g : ℕ → ℕ) {A B C : ℕ} (ε : ℕ)
    (hBA : B ≤ A) (hCB : C ≤ B) (hp : A%2=B%2) :
    (∑ e ∈ degrees A ε, if A-e ≤ B ∧ B-(A-e) ≤ C then g (B-(A-e)) else 0)
      = ∑ d ∈ degrees C ε, g d := by
  rw [← sum_filter]
  refine sum_bij (fun e _ => B-(A-e)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    simp only [degrees,mem_filter, mem_range] at he ⊢
    omega
  · intro e he f hf
    simp only [degrees,mem_filter, mem_range] at he hf
    omega
  · intro d hd
    refine ⟨A-(B-d),?_,?_⟩
    · simp only [degrees,mem_filter, mem_range] at hd ⊢
      omega
    · simp only [degrees,mem_filter, mem_range] at hd
      omega

theorem parity (T : Tower X K N D s) (f : X ⟶ Y)
    (h : T.Independent f) (_hi : i ≤ s) (ε : ℕ) :
    (s+1-i) * bettiSum K Y (N-s*D) ε ≤ total ⊥ (T.C i) ε := by
  let g (d : ℕ) := finrank K (Cohomology K Y d)
  let W (e j : ℕ) := if N-i*D-e ≤ N-j*D ∧ N-j*D-(N-i*D-e) ≤ N-s*D then
    g (N-j*D-(N-i*D-e)) else 0
  have hv : ∀ j ∈ Icc i s, ∑ e ∈ degrees (N-i*D) ε, W e j = bettiSum K Y (N-s*D) ε := by
    intro j hj
    obtain ⟨hij,hjs⟩ := mem_Icc.mp hj
    have h₁ := Nat.mul_le_mul_right D hij
    have h₂ := Nat.mul_le_mul_right D hjs
    have he (l : ℕ) : (l*D)%2=0 := by rw [Nat.mul_mod, T.even, mul_zero]; rfl
    apply shifted_sum g ε (by omega) (by omega)
    have h₃ := T.fits
    have e₁ := he i
    have e₂ := he j
    omega
  calc
    _ = ∑ _j ∈ Icc i s, bettiSum K Y (N-s*D) ε := by rw [sum_const, Nat.card_Icc, smul_eq_mul]
    _ = ∑ j ∈ Icc i s, ∑ e ∈ degrees (N-i*D) ε, W e j :=
      (sum_congr rfl hv).symm
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      simp only [degrees,mem_filter,mem_range] at he
      unfold W
      rw [← sum_filter]
      apply T.rank f h _ (by omega)
      intro j hj
      simpa only [mem_filter,mem_Icc,and_assoc] using hj

theorem lower [Fintype K] (T : Tower X K N D s) (f : X ⟶ Y)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D))
    (hf : T.Projects f β) (h : T.Independent f) (hi : i ≤ s) :
    Fintype.card K ^ s * volume ⊥ β ≤ (Fintype.card K - 1) ^ s * volume ⊥ (T.C 0) ∧
    Fintype.card K ^ i * ((s+1-i) * bettiMax K Y (N-s*D)) ≤
      (Fintype.card K - 1) ^ i * volume ⊥ (T.C 0) := by
  have hp (j : ℕ) (hj : j ≤ s) : CapPath K ⊥ j (T.C 0) (T.C j) := by
    simpa only [Nat.sub_zero] using T.path (Nat.zero_le j) hj
  constructor
  · exact (Nat.mul_le_mul_left _ (push_volume f _ β hf)).trans (path_bound ⊥ s _ _ (hp s le_rfl))
  · have hh (ε : ℕ) := (T.parity f h hi ε).trans (class_bound ⊥ (T.C i) ε)
    unfold bettiMax
    rw [← Nat.mul_max_mul_left]
    exact (Nat.mul_le_mul_left _ (max_le (hh 0) (hh 1))).trans (path_bound ⊥ i _ _ (hp i hi))

end Tower

end
end CapVolume
