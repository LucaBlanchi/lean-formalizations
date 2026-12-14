module

public import AiMath.QuantumHammingReadoutBound

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- Actual Born mass of a predicate on the literal finite readout labels. -/
noncomputable def readoutMass {n d T : ℕ} [NeZero d] {W X : Type*} [Fintype W]
    (A : ReadoutAlgorithm n d W X T) (x : Cube n) (P : X→Prop) [DecidablePred P] : ℝ :=
  ∑p,if P (A.readout p) then Complex.normSq ((A.finalState x).ofLp p) else 0

 theorem readoutMass_nonneg {n d T : ℕ} [NeZero d] {W X : Type*} [Fintype W]
    (A : ReadoutAlgorithm n d W X T) (x : Cube n) (P : X→Prop) [DecidablePred P] :
    0≤readoutMass A x P := by
  unfold readoutMass
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

 theorem readoutMass_le_one {n d T : ℕ} [NeZero d] {W X : Type*} [Fintype W]
    (A : ReadoutAlgorithm n d W X T) (x : Cube n) (P : X→Prop) [DecidablePred P] :
    readoutMass A x P≤1 := by
  unfold readoutMass
  calc
    _ ≤ ∑p,Complex.normSq ((A.finalState x).ofLp p) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs
      · exact le_rfl
      · exact Complex.normSq_nonneg _
    _ = 1 := by
      simp only [Complex.normSq_eq_norm_sq]
      rw [←EuclideanSpace.norm_sq_eq,A.norm_finalState]
      norm_num

/-- Extension by zero preserves predicate mass for every readout that
agrees on the embedded basis. Labels on unused basis vectors are irrelevant. -/
theorem extend_readout_mass {ι κ X : Type*} [Fintype ι] [Fintype κ]
    (j : ι↪κ) (v : EuclideanSpace ℂ ι) (out : ι→X) (out' : κ→X)
    (hout : ∀a,out' (j a)=out a) (P : X→Prop) [DecidablePred P] :
    (∑p : κ,if P (out' p) then
      Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p) else 0)=
      ∑a : ι,if P (out a) then Complex.normSq (v.ofLp a) else 0 := by
  classical
  let S : Finset κ:=Finset.univ.image j
  let f : κ→ℝ:=fun p=>if P (out' p) then
    Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p) else 0
  change (∑p,f p)=_
  calc
    _ = ∑p∈S,f p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro p _ hnot
      have hp : p∉Set.range j := by
        rintro ⟨a,rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      change (if P (out' p) then Complex.normSq ((AiMath.QuantumAGZCompat.extendByZero j v).ofLp p) else 0)=0
      rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp v]
      split_ifs <;>simp only [Complex.normSq_zero]
    _ = ∑a : ι,f (j a) :=Finset.sum_image (fun _ _ _ _ h=>j.injective h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [f,hout,agz_extend_apply_emb]

/-- A comparison vector need not have unit norm: if its bad coordinates
vanish, the actual bad Born mass is bounded by squared vector distance. -/
theorem bad_basis_mass_le_distance_sq {κ : Type*} [Fintype κ]
    (v u : EuclideanSpace ℂ κ) (Bad : κ→Prop) [DecidablePred Bad]
    (hu : ∀p,Bad p→u.ofLp p=0) :
    (∑p,if Bad p then Complex.normSq (v.ofLp p) else 0)≤‖v-u‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro p _
  simp only [Complex.normSq_eq_norm_sq]
  change (if Bad p then ‖v.ofLp p‖^2 else 0)≤‖v.ofLp p-u.ofLp p‖^2
  by_cases hp : Bad p
  · simp only [if_pos hp,hu p hp,sub_zero]
    exact le_rfl
  · rw [if_neg hp]
    exact sq_nonneg _

#print axioms bad_basis_mass_le_distance_sq
#print axioms extend_readout_mass
#print axioms readoutMass_le_one
end AiMath.Quantum.Hamming
