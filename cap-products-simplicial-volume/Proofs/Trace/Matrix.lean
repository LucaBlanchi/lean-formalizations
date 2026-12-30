module

public import Proofs.Trace.Columns
public import Proofs.Trace.Orbit

/-! The column annihilator as an idempotent over the original algebra. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


theorem val_sum (x : Fin n → Alg A) (z : H) :
    (∑ i, x i).val z = ∑ i, (x i).val z := map_sum (orbit A z) _ _

omit [CompleteSpace H] in
theorem decompose (x : V n H) : ∑ i, inj i (x i) = x := by
  ext j
  change PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n => H) j (∑ i, inj i (x i)) = x j
  rw [map_sum]
  change ∑ i, (inj i (x i)) j = _
  simp [inj_apply]

variable (a : Mat (Alg A) n m)

def block (i j : Fin n) : H →L[ℂ] H :=
  (PiLp.proj 2 _ i).comp ((proj a).comp (inj j))

theorem block_mem (i j : Fin n) : block a i j ∈ A := by
  suffices block a i j ∈ A.commutant.commutant by simpa using this
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro s hs
  ext z
  change diag n s (proj a (inj j z)) i = proj a (inj j (s z)) i
  rw [diag_proj a hs,diag_inj]

def p : Mat (Alg A) n n := fun i j => ⟨block a i j,block_mem a i j⟩

theorem p_apply (i j : Fin n) (z : H) : (p a i j).val z = proj a (inj j z) i := rfl

theorem p_sum (i : Fin n) (x : V n H) :
    ∑ j, (p a i j).val (x j) = proj a x i := by
  let g := (PiLp.proj 2 (𝕜 := ℂ) _ i).comp (proj a)
  change ∑ j, g (inj j (x j)) = g x
  rw [← map_sum,decompose]

theorem p_idem (i j : Fin n) : ∑ l, p a i l * p a l j = p a i j := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  rw [val_sum]
  change ∑ l, (p a i l).val (proj a (inj j z) l) = _
  rw [p_sum,proj_idem,p_apply]

theorem p_zero (i : Fin n) (j : Fin m) : ∑ l, p a i l * a l j = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  rw [val_sum]
  change ∑ l, (p a i l).val (col a j z l) = 0
  rw [p_sum,proj_col]
  rfl

theorem row_zero (b : Mat D n m) (c : Mat D m k)
    (h : ∀ i j, ∑ l, b i l * c l j = 0) : (row b).range ≤ (row c).ker := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext j
  change ∑ l, (∑ i, x i * b i l) * c l j = 0
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,h]

theorem lift_zero {E : Type u} [Ring E] (f : D →+* E)
    {b : Mat D n m} {c : Mat D m k} (h : ∀ i j, ∑ l, b i l * c l j = 0) (i j) :
    ∑ l, lift f b i l * lift f c l j = 0 := by
  simp [lift,← map_mul,← map_sum,h]

end CapVolume.Trace
