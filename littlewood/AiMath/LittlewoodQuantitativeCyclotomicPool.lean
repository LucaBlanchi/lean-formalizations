module

public import AiMath.LittlewoodSmallMahlerPool
public import AiMath.LittlewoodCyclotomicOrderData

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid OdlyzkoPoonen
open scoped Classical

/-- The irreducible measure-one pool: X and the cyclotomic polynomials
of bounded order. Including order zero only enlarges the bound. -/
noncomputable def cyclotomicCutoffPool (L : ℕ) : Finset ℤ[X] :=
  insert X ((Finset.range (2*L^2+1)).image (fun k => cyclotomic k ℤ))

theorem cyclotomicCutoffPool_card (L : ℕ) : (cyclotomicCutoffPool L).card≤2*L^2+2 := by
  calc
    _≤((Finset.range (2*L^2+1)).image (fun k => cyclotomic k ℤ)).card+1 := Finset.card_insert_le _ _
    _≤(Finset.range (2*L^2+1)).card+1 := Nat.add_le_add_right Finset.card_image_le 1
    _=2*L^2+2 := by simp

/-- Normalization removes the possible unit in an irreducible cyclotomic
factor. This applies to normalized factors of a nonmonic D as well. -/
theorem normalized_irreducible_cyclotomic_eq {p : ℤ[X]} (hp : Irreducible p)
    (hnorm : normalize p=p) (hcyc : HasCyclotomicDivisor p) :
    ∃ k : ℕ, 0<k ∧ p=cyclotomic k ℤ := by
  obtain ⟨k,hk,hdiv⟩ := hcyc
  have h := normalize_eq_normalize_iff_associated.mpr
    ((cyclotomic.irreducible hk).associated_of_dvd hp hdiv).symm
  rw [hnorm,(cyclotomic.monic k ℤ).normalize_eq_self] at h
  exact ⟨k,hk,h⟩

/-- Every normalized irreducible of bounded degree and measure one is
in a pool of quadratic size in the degree cutoff. Multiplicities are not
bounded here or silently dropped. -/
theorem measure_one_irreducible_mem_cutoffPool {p : ℤ[X]} (hp : Irreducible p)
    (hnorm : normalize p=p) (L : ℕ) (hdeg : p.natDegree≤L)
    (hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure≤1) : p∈cyclotomicCutoffPool L := by
  by_cases hX : X ∣ p
  · have h := normalize_eq_normalize_iff_associated.mpr
      ((irreducible_X : Irreducible (X:ℤ[X])).associated_of_dvd hp hX).symm
    rw [hnorm,(monic_X : (X:ℤ[X]).Monic).normalize_eq_self] at h
    simp [cyclotomicCutoffPool,h]
  · have heq : (p.map (Int.castRingHom ℂ)).mahlerMeasure=1 :=
      le_antisymm hM (one_le_mahlerMeasure_of_ne_zero hp.ne_zero)
    have hpos := natDegree_pos_of_nonunit_mahler_le_one p hp.ne_zero hp.not_isUnit hM
    have hcyc : HasCyclotomicDivisor p := cyclotomic_dvd_of_mahlerMeasure_eq_one heq hX
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos))
    obtain ⟨k,hk,rfl⟩ := normalized_irreducible_cyclotomic_eq hp hnorm hcyc
    rw [natDegree_cyclotomic] at hdeg
    have horder : k≤2*L^2 := (order_le_two_totient_sq k).trans (by gcongr)
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩

/-- In particular, every normalized factor not in the quadratic-size
pool consumes degree greater than L or positive logarithmic measure. -/
theorem outside_cutoffPool_degree_or_measure {D p : ℤ[X]} (hp : p∈normalizedFactors D)
    (L : ℕ) (hout : p∉cyclotomicCutoffPool L) :
    L<p.natDegree ∨ 1<(p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  by_cases hdeg : L<p.natDegree
  · exact Or.inl hdeg
  · right
    by_contra hM
    exact hout (measure_one_irreducible_mem_cutoffPool
      (irreducible_of_normalized_factor p hp) (normalize_normalized_factor p hp) L
      (by omega) (by linarith))

#print axioms measure_one_irreducible_mem_cutoffPool
end AiMath.Littlewood
