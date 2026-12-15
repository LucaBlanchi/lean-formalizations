module

public import Matrices.EntryBadCRT
public import Matrices.EntryResidueUpper
public import Matrices.FlagEntryCell
public import Matrices.SectionShortGenerators
public import Matrices.FrobCube

@[expose] public section


namespace Matrices
open Matrix Submodule Module
noncomputable section

variable {n : ℕ}

def embedRow (i : Fin n) : (Fin n → ℤ) →ₗ[ℤ] Matrix (Fin n) (Fin n) ℤ where
  toFun z := Matrix.of fun j k => if i = j then z k else 0
  map_add' x y := by ext j k; by_cases h : i = j <;> simp [h]
  map_smul' c x := by ext j k; by_cases h : i = j <;> simp [h]

theorem line_short_generators (v : Fin n → ℤ) (P : Submodule ℚ (Fin n → ℚ))
    (hP : ∀ z, z ∈ rationalSection P ↔ dotProduct z v = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) (ha : ∃ m : ℤ,A *ᵥ v = m • v) :
    let d := finrank ℚ P
    let B := max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1)))
    A ∈ span ℤ {Y : Matrix (Fin n) (Fin n) ℤ |
      (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ n*B} := by
  intro d B
  let S := span ℤ {Y : Matrix (Fin n) (Fin n) ℤ |
    (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ n*B}
  have hb : 1 ≤ B := le_max_left _ _
  have hb' := zero_le_one.trans hb
  have hh (Y : Matrix (Fin n) (Fin n) ℤ) (hy : ∃ m : ℤ,Y *ᵥ v = m • v)
      (hz : ∀ i j, |(Y i j : ℝ)| ≤ B) : Y ∈ S := by
    refine subset_span ⟨hy,?_⟩
    have hu := frob_le_of_entries (A := Y.map (Int.castRingHom ℝ)) hb' hz
    simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using hu
  have hi : (1 : Matrix (Fin n) (Fin n) ℤ) ∈ S := by
    apply hh 1 ⟨1,by simp⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h,hb,hb']
  have hr (i : Fin n) : rationalSection P ≤ S.comap (embedRow i) := by
    rw [section_short_generators P]
    apply span_le.mpr
    intro z hz
    change embedRow i z ∈ S
    apply hh
    · refine ⟨0,?_⟩
      funext j
      rw [zero_smul,Pi.zero_apply,mulVec,dotProduct]
      by_cases h : i = j
      · simpa only [embedRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,h,
          ite_true,dotProduct] using (hP z).mp hz.1
      · simp [embedRow,h]
    · intro j k
      by_cases h : i = j
      · have hk : |(z k : ℝ)| ≤ ‖euclideanIntVector z‖ := by
          simpa only [Real.norm_eq_abs, show euclideanIntVector z k = (z k : ℝ) from
            castRealVec_apply z k] using PiLp.norm_apply_le (euclideanIntVector z) k
        simpa [embedRow,h] using (show |(z k : ℝ)| ≤ B from hk.trans (hz.2.trans (le_max_right (1:ℝ) _)))
      · simp [embedRow,h,hb']
  obtain ⟨m,hm⟩ := ha
  let Y := A - m • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hy : Y *ᵥ v = 0 := by
    unfold Y
    rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,hm,sub_self]
  have hde : Y = ∑ i,embedRow i (Y.row i) := by
    ext j k
    simp [Matrix.sum_apply,embedRow]
  have hym : Y ∈ S := by
    rw [hde]
    apply S.sum_mem
    intro i _
    exact hr i ((hP _).mpr (congrFun hy i))
  exact (S.sub_mem_iff_left (S.smul_mem m hi)).mp hym

end
end Matrices

namespace Matrices
open Matrix Submodule Module
noncomputable section

variable {n r : ℕ} (l : Fin n → Fin r) (γ : GL (Fin n) ℤ)

def conjugatedEntry : Matrix (Fin n) (Fin n) ℤ →ₗ[ℤ] (FlagEntry l → ℤ) where
  toFun A a := ((γ⁻¹).val * A * γ.val) a.val.1 a.val.2
  map_add' A B := by funext a; simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by funext a; simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

@[simp] theorem conjugatedEntry_flagIntMatrix (v : FlagEntry l → ℤ) :
    conjugatedEntry l γ (flagIntMatrix l γ v) = v := by
  funext a
  change ((γ⁻¹).val * flagIntMatrix l γ v * γ.val) a.val.1 a.val.2 = _
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  simp [entryMat,a.property]

theorem flagIntMatrix_conjugatedEntry (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0) :
    flagIntMatrix l γ (conjugatedEntry l γ A) = A := by
  have he : entryMat l (conjugatedEntry l γ A) = (γ⁻¹).val * A * γ.val := by
    ext i j
    by_cases hij : l i ≤ l j
    · simp [entryMat,hij,conjugatedEntry]
    · rw [h i j (lt_of_not_ge hij)]; simp [entryMat,hij]
  rw [flagIntMatrix,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Units.mul_inv,Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

def entryPoint (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l)) :
    (FlagEntry l → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (FlagEntry l) where
  toFun v := e (intPoint v)
  map_add' a b := by rw [← map_add]; congr 1; ext i; simp [intPoint]
  map_smul' c a := by
    rw [RingHom.id_apply,← map_zsmul]
    congr 1
    ext i
    simp [intPoint]

theorem line_entry_successive (v : Fin n → ℤ) (P : Submodule ℚ (Fin n → ℚ))
    (hP : ∀ z, z ∈ rationalSection P ↔ dotProduct z v = 0)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : ∀ z, ‖e (intPoint z)‖ = frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ)))
    (hn : 0 < Fintype.card (FlagEntry l)) :
    let d := finrank ℚ P
    successive (entryLattice e) (Fintype.card (FlagEntry l) - 1) ≤
      n * max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1))) := by
  intro d
  let B := (n:ℝ) * max 1 ((d:ℝ) * 2^d * (2^d * successive (euclideanSection P) (d-1)))
  let E := EuclideanSpace ℝ (FlagEntry l)
  let U := span ℝ {x : E | x ∈ entryLattice e ∧ ‖x‖ ≤ B}
  let f := (entryPoint l e).comp (conjugatedEntry l γ)
  let S := {Y : Matrix (Fin n) (Fin n) ℤ |
    (∃ m : ℤ,Y *ᵥ v = m • v) ∧ frob (Y.map (Int.castRingHom ℝ)) ≤ B}
  have hsub : span ℤ S ≤ (U.restrictScalars ℤ).comap f := by
    apply span_le.mpr
    intro A hA
    change e (intPoint (conjugatedEntry l γ A)) ∈ U
    refine subset_span ⟨(mem_entryLattice e).mpr ⟨_,rfl⟩,?_⟩
    rw [he,flagIntMatrix_conjugatedEntry l γ A ((hγ A).mp hA.1)]
    exact hA.2
  have htop : U = ⊤ := by
    apply top_unique
    rw [← (show span ℝ (entryLattice e : Set E) = ⊤ from IsZLattice.span_top)]
    apply span_le.mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (mem_entryLattice e).mp hx
    have hz : ∃ m : ℤ,flagIntMatrix l γ z *ᵥ v = m • v := by
      apply (hγ _).mpr
      intro i j hij
      simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
      simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
      simp [entryMat,hij.not_ge]
    have hu := hsub (line_short_generators v P hP _ hz)
    change e (intPoint (conjugatedEntry l γ (flagIntMatrix l γ z))) ∈ U at hu
    rwa [conjugatedEntry_flagIntMatrix] at hu
  unfold successive
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one),?_⟩
  change _ ≤ finrank ℝ U
  rw [htop,finrank_top,finrank_euclideanSpace]
  omega

end
end Matrices

namespace Matrices
open Matrix Real MeasureTheory Metric

theorem flag_bad_entry_upper {r : ℕ} (m : Fin r → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : ℝ}, 0 < S → 16 * log (2 * (tuplePrimeThreshold m : ℝ)) ≤ log S →
      ∀ (e : EuclideanSpace ℝ (FlagEntry (flagLevel m)) ≃L[ℝ]
          EuclideanSpace ℝ (FlagEntry (flagLevel m))) {T : ℝ},
      S ^ ((1:ℝ)/4) * latticeCellRadius (entryLattice e) ≤ T →
      ∀ (s : Set (FlagEntry (flagLevel m) → ℤ)),
      (∀ v ∈ s, ‖e (intPoint v)‖ ≤ T) →
      (∀ v ∈ s, ¬ FullJointGalois m (fun i => (entryDiagonal m v i).charpoly)) →
      s.Finite ∧ (s.ncard : ℝ) ≤
        ((∏ i,(m i).factorial : ℕ) : ℝ) * exp (-c * sqrt (log S)) *
        (2*T)^Fintype.card (FlagEntry (flagLevel m)) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel m))) 1) /
        |LinearMap.det e.toLinearMap| := by
  obtain ⟨c,hc,h⟩ := entry_bad_decay m
  refine ⟨c,hc,fun {S} hS hl e {T} ht s hs ha => ?_⟩
  obtain ⟨q,B,hq,hq',hd,hb⟩ := h hS hl
  have hp := latticeCellRadius_nonneg (entryLattice e)
  have ht' := (mul_le_mul_of_nonneg_right hq' hp).trans ht
  have ht0 : 0 ≤ T := (mul_nonneg (by positivity) hp).trans ht
  obtain ⟨hf,hu⟩ := entry_residue_upper e hq B ht' s hs (fun v hv => hb v (ha v hv))
  refine ⟨hf,hu.trans ?_⟩
  gcongr

end Matrices
