module

public import AiMath.QuantumCubeBasis
public import AiMath.QuantumCubeProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- Even-parity input set, expressed by its full Walsh character. -/
abbrev EvenCube (n : ℕ) := {x : Cube n // walsh Finset.univ x=1}

noncomputable def evenInputs (n : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walsh Finset.univ x=1)

 theorem walsh_eq_one_or_neg_one {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x=1 ∨ walsh S x= -1 := by
  have hs := walsh_sq S x
  have hp : (walsh S x-1)*(walsh S x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h|h
  · left; linarith
  · right; linarith

 theorem walsh_compl_mul {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh Sᶜ x*walsh S x=walsh Finset.univ x := by
  simp only [walsh,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hs : i ∈ S <;> simp [hs]

 theorem walsh_compl {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh Sᶜ x=walsh S x*walsh Finset.univ x := by
  have hs := walsh_sq S x
  have hh := walsh_compl_mul S x
  have hn : walsh S x≠0 := by intro h; rw [h] at hs; norm_num at hs
  apply mul_right_cancel₀ hn
  calc
    _ = walsh Finset.univ x := hh
    _ = walsh Finset.univ x*(walsh S x*walsh S x) := by rw [hs,mul_one]
    _ = _ := by ring

 theorem complementary_walsh_agree_even {n : ℕ} (S : Finset (Fin n)) (x : EvenCube n) :
    walsh Sᶜ x.1=walsh S x.1 := by rw [walsh_compl,x.2,mul_one]

 theorem even_indicator {n : ℕ} (x : Cube n) :
    (if walsh Finset.univ x=1 then (1:ℝ) else 0)=(1+walsh Finset.univ x)/2 := by
  rcases walsh_eq_one_or_neg_one (Finset.univ : Finset (Fin n)) x with h|h <;> simp [h] <;> norm_num

/-- Literal restricted character inner products. Complementary frequencies
are exactly the only additional coincident pair on the even-parity half. -/
theorem even_walsh_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x ∈ evenInputs n,walsh S x*walsh T x) =
      (1/2:ℝ)*((if S=T then (2:ℝ)^n else 0)+(if Sᶜ=T then (2:ℝ)^n else 0)) := by
  have hp (x : Cube n) :
      (if walsh Finset.univ x=1 then walsh S x*walsh T x else 0) =
        (1/2:ℝ)*(walsh S x*walsh T x+walsh Sᶜ x*walsh T x) := by
    have he := even_indicator x
    have hi : (if walsh Finset.univ x=1 then walsh S x*walsh T x else 0) =
        (if walsh Finset.univ x=1 then (1:ℝ) else 0)*(walsh S x*walsh T x) := by split_ifs <;> simp
    rw [hi,he,walsh_compl]
    ring
  simp only [evenInputs,Finset.sum_filter,hp,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [walsh_orthogonality,walsh_orthogonality]

/-- Actual size of the even-parity half, with the necessary n>0 boundary. -/
theorem evenInputs_card (n : ℕ) (hn : 0<n) : ((evenInputs n).card:ℝ)=(2:ℝ)^n/2 := by
  have hu : (Finset.univ : Finset (Fin n))≠∅ := by
    have hi : (⟨0,hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    intro h
    rw [h] at hi
    exact Finset.notMem_empty _ hi
  have hh := even_walsh_orthogonality (∅ : Finset (Fin n)) ∅
  simpa [hu,div_eq_mul_inv,mul_comm] using hh

/-- At every budget q≥floor(n/2), each complementary frequency pair has
at least one retained member, including odd n. -/
theorem complementary_cutoff_coverage (n q : ℕ) (hq : n/2≤q) (S : Finset (Fin n)) :
    S ∈ cutoff n q ∨ Sᶜ ∈ cutoff n q := by
  have hs : S.card≤n := by simpa using Finset.card_le_univ S
  have hc : (Sᶜ).card=n-S.card := by simpa only [Finset.card_compl,Fintype.card_fin]
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

#print axioms even_walsh_orthogonality
#print axioms complementary_cutoff_coverage
end AiMath.Quantum
