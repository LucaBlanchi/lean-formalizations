module

public import Matrices.AdelicCanonicalHaar
public import Matrices.SingularNull

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Prescribed

theorem additive_complex_ae (n : ℕ) :
    ∀ᵐ A ∂complexVol n, A.det ≠ 0 := by
  classical
  let T (t : ℂ) : Csq n := scalar (Fin n) t
  have ht : Continuous T := by
    exact continuous_matrix fun i j => by
      by_cases h : i = j <;> simp [T, scalar_apply,h] <;> fun_prop
  let p := fun (A : Csq n) (t : ℂ) => (A + T t).det ≠ 0
  have hb : BorelSpace (Csq n) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
  have hm : MeasurableSet {z : Csq n × ℂ | p z.1 z.2} := by
    exact (isOpen_ne_fun (continuous_fst.add (ht.comp continuous_snd)).matrix_det
      continuous_const).measurableSet
  have h (A : Csq n) : ∀ᵐ t : ℂ, p A t := by
    rw [ae_iff]
    refine measure_mono_null (t := ((-A).charpoly.roots.toFinset : Set ℂ)) ?_
      (Finset.measure_zero _ _)
    intro t ht
    have hz : (A + T t).det = 0 := not_ne_iff.mp ht
    rw [Finset.mem_coe, Multiset.mem_toFinset,Polynomial.mem_roots (charpoly_monic _).ne_zero,
      Polynomial.IsRoot,eval_charpoly]
    rw [add_comm] at hz
    simpa [T] using hz
  have hσ : SigmaFinite (complexVol n) := inferInstanceAs (SigmaFinite (volume : Measure (Fin n → Fin n → ℂ)))
  have hi : (complexVol n).IsAddRightInvariant :=
    inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure (Fin n → Fin n → ℂ)))
  obtain ⟨t,ht'⟩ := ((Measure.ae_ae_comm (p := p) (μ := complexVol n)
    (ν := volume) hm).mp (Filter.Eventually.of_forall h)).exists
  rw [ae_iff] at ht' ⊢
  rw [← measure_preimage_add_right (complexVol n) (T t)]
  exact ht'

end Matrices
