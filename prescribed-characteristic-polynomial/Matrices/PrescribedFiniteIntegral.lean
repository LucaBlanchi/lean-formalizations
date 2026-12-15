module

public import Matrices.PrescribedFinitePull

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n a : ℕ}

theorem integralVec_basis (i : Fin a) :
    integralVec (Pi.single i (1 : FinRing K) : Fin a → FinRing K) := by
  intro j
  by_cases h : j=i
  · subst j;rw [Pi.single_eq_same];exact (finInt K).one_mem
  rw [Pi.single_eq_of_ne h];exact (finInt K).zero_mem

theorem integralVec_mul (M : Matrix (Fin a) (Fin n) (FinRing K))
    (hM : ∀ i j,M i j ∈ finInt K) {x : Fin n → FinRing K} (hx : integralVec x) :
    integralVec (M *ᵥ x) := by
  intro i
  change (∑ j,M i j * x j) ∈ finInt K
  exact (finInt K).sum_mem fun j _ => (finInt K).mul_mem (hM i j) (hx j)

theorem integralMatrix_iff (M : Matrix (Fin n) (Fin n) (FinRing K)) :
    M ∈ (integralMatrixMap K n).range ↔
      ∀ x,integralVec x → integralVec (M *ᵥ x) := by
  rw [finiteIntegral_entries]
  refine ⟨fun h _ => integralVec_mul M h, fun h i j => ?_⟩
  have hh := h _ (integralVec_basis j) i
  simpa [Matrix.mulVec_single] using hh

theorem finite_clear (x : FinRing ℚ) :
    ∃ d : ℕ,d ≠ 0 ∧ d • x ∈ finInt ℚ := by
  obtain ⟨b,hb⟩ := additive_finite_approx x
  let f := algebraMap ℚ (FinRing ℚ)
  change x - f b ∈ finInt ℚ at hb
  refine ⟨b.den,b.den_nz,?_⟩
  have hg : b.den • f b ∈ finInt ℚ := by
    rw [← map_nsmul,nsmul_eq_mul,Rat.den_mul_eq_num,map_intCast]
    exact ⟨b.num, map_intCast _ _⟩
  have hx := (finInt ℚ).toAddSubgroup.nsmul_mem hb b.den
  rw [smul_sub] at hx
  simpa using (finInt ℚ).add_mem hx hg

theorem finite_clear_matrix (M : Matrix (Fin n) (Fin n) (FinRing ℚ)) :
    ∃ d : ℕ,d ≠ 0 ∧ ∀ x,integralVec x → integralVec (M *ᵥ (d • x)) := by
  choose d hd he using fun i : Fin n × Fin n => finite_clear (M i.1 i.2)
  let m := ∏ i,d i
  refine ⟨m,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),fun x hx => ?_⟩
  rw [Matrix.mulVec_smul,← Matrix.smul_mulVec]
  refine integralVec_mul _ (fun i j => ?_) hx
  change m • M i j ∈ finInt ℚ
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
  dsimp [m]
  rw [hc,mul_comm,mul_smul]
  exact (finInt ℚ).toAddSubgroup.nsmul_mem (he (i,j)) _

end
end Matrices.Prescribed
