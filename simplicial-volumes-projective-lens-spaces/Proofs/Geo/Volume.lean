module

public import Proofs.Geo.Detect

/-! Integral and 2-adic simplicial volume on actual singular fundamental cycles. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {D : Type} [NormedCommRing D]

def size (z : Sc D X n) := ∑ x ∈ z.support, ‖z x‖

lemma size_le_sum {ι : Type} (s : Finset ι) (f : ι → Sc D X n) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  let t := (∑ i ∈ s, f i).support
  calc
    _ ≤ ∑ x ∈ t, ∑ i ∈ s, ‖f i x‖ := by
      unfold size
      apply sum_le_sum
      intro x _
      rw [Finsupp.finsetSum_apply]
      apply norm_sum_le
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      unfold size
      calc
        _ = ∑ x ∈ t ∩ (f i).support, ‖f i x‖ := by
          symm
          refine sum_subset inter_subset_left ?_
          intro x hx h'
          simp [hx] at h'
          simp [h']
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _

lemma size_smul_cell (x : Sing X n) (a : D) : size (a • cell (A:=D) x) = ‖a‖ := by
  by_cases e : a = 0
  · simp [e,size]
  simp [size,cell,Finsupp.support_single _ e]

lemma size_cheap [NormOneClass D] {z : Sc D X n} (e : Cheap z k) : size z ≤ k := by
  obtain ⟨f,q,rfl⟩ := e
  apply (size_le_sum _ _).trans
  suffices (∑ i, size (f i)) ≤ ∑ _i : Fin k, (1:ℝ) by simpa using this
  apply sum_le_sum
  intro i _
  rcases q i with e|⟨x,e⟩
  · simp [e,size]
  rw [e,←one_smul D (cell (A:=D) x),size_smul_cell,norm_one]

lemma size_int (z : Sc ℤ (Lens h) (n+1)) : size z = intMass (terms z) := by
  simp [Int.norm_eq_abs,size,intMass,terms,Finset.sum_map_toList,Function.comp_def]

lemma size_padic (z : Sc ℤ_[2] (Lens h) (n+1)) : size z = mass (terms z) := by
  simp [size,mass,terms,Finset.sum_map_toList,Function.comp_def]

lemma integral_projective (k : ℕ) :
    LeastBasis (fun z : Sc ℤ (Odd 2 k) (2*k+2) => size z) (2^k) := by
  have l (z : Sc ℤ (Odd 2 k) (2*k+2)) (e : Basis Set.univ z) : 2^k ≤ size z := by
    rw [size_int]
    have t := (std_integral k).2 _ (terms_degree z) (terms_closed e.2.1)
      (terms_detect (by decide : 2 ∣ 2) _ (projective_odd k).2 e)
    exact_mod_cast t
  refine ⟨⟨_,odd_basis 2 k,le_antisymm ?_ (l _ (odd_basis 2 k))⟩,l⟩
  simpa using size_cheap (odd_cheap (A:=ℤ) k)

lemma adic_projective (k : ℕ) :
    LeastBasis (fun z : Sc ℤ_[2] (Odd 2 k) (2*k+2) => size z) (2^k) := by
  have l (z : Sc ℤ_[2] (Odd 2 k) (2*k+2)) (e : Basis Set.univ z) : 2^k ≤ size z := by
    rw [size_padic]
    exact (padic_projective k).2 _ (terms_degree z) (terms_closed e.2.1)
      (terms_detect (by decide : 2 ∣ 2) _ (projective_odd k).2 e)
  refine ⟨⟨_,odd_basis 2 k,le_antisymm ?_ (l _ (odd_basis 2 k))⟩,l⟩
  simpa using size_cheap (odd_cheap (A:=ℤ_[2]) k)

lemma adic_lens (hm : 8 ∣ r) (k : ℕ)
    (z : Sc ℤ_[2] (Odd r (k+1)) (2*(k+1)+2)) (e : Basis Set.univ z) :
    2^(k+2) ≤ size z := by
  rw [size_padic]
  exact padic_lens hm k _ (terms_degree z) (terms_closed e.2.1)
    (terms_detect (by omega : 2 ∣ r) _ (lens_odd (dvd_trans (by decide : 4 ∣ 8) hm) k).2 e)

end CyclicBar.Geo
