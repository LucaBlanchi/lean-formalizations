module

public import Matrices.SieveHalfSquares
public import Matrices.SieveHalfGoodReduction
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Matrices

open Polynomial Finset

noncomputable def sieveBadFactor (P : ℤ[X]) (d c : ℤ) : ℤ :=
  d * c * P.leadingCoeff * sieveResultant P

/-- Occupied residue classes of square values on a progression for every
sufficiently large prime away from d, the step and the two polynomial invariants. -/
theorem sieve_progression_mod {P : ℤ[X]} (h : 0 < P.natDegree) {d a c : ℤ}
    (S : Finset ℕ) (hS : ∀ k ∈ S, ∃ z : ℤ, d * P.eval (a+c*k) = z^2)
    {p : ℕ} (hp : Nat.Prime p) (hlarge : 1000*P.natDegree^2 < p)
    (hgood : ¬ (p:ℤ) ∣ sieveBadFactor P d c) :
    10 * (S.image (fun k => k%p)).card ≤ 9 * p := by
  classical
  let inst : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (AlgebraicClosure (ZMod p))
  let F : (AlgebraicClosure (ZMod p))[X] := C (d:(AlgebraicClosure (ZMod p))) * P.map f
  have hn : (sieveBadFactor P d c:(AlgebraicClosure (ZMod p))) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    exact hgood
  simp only [sieveBadFactor, Int.cast_mul, mul_ne_zero_iff] at hn
  obtain ⟨⟨⟨hd,hc⟩,hL⟩,hR⟩ := hn
  obtain ⟨y,hy⟩ := sieve_simple_map P h hd hL hR
  have hm : 1000*F.natDegree^2 < p := by
    have hu : F.natDegree ≤ P.natDegree :=
      (natDegree_C_mul_le _ _).trans natDegree_map_le
    exact lt_of_le_of_lt (by gcongr) hlarge
  let R := S.image (fun k => k%p)
  let g (t : ℕ) : (AlgebraicClosure (ZMod p)) := f (a + c*t)
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have ht (z : ℤ) : f z ^ p = f z := by
    rw [show f z = φ (z:ZMod p) by rw [map_intCast]; rfl, ← map_pow, ZMod.pow_card]
  have hg (i j : ℕ) : g i = g j ↔ i%p = j%p := by
    have he (k : ℕ) : g k = (a:(AlgebraicClosure (ZMod p))) + (c:(AlgebraicClosure (ZMod p))) * φ (k:ZMod p) := by simp [g,f]
    rw [he, he, add_right_inj, mul_right_inj' hc, φ.injective.eq_iff,
      ZMod.natCast_eq_natCast_iff']
  have hi : Set.InjOn g R := by
    intro i hi j hj hij
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    simpa only [Nat.mod_mod] using (hg _ _).mp hij
  change 10 * R.card ≤ _
  rw [← card_image_of_injOn hi]
  apply sieve_square_residues (F := F) hy hp hm
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz⟩ := hS k hk
  rw [(hg (k%p) k).mpr (Nat.mod_mod _ _)]
  refine ⟨ht _, f z, ?_, ht z⟩
  unfold F g
  rw [eval_mul, eval_C, eval_map_apply, ← map_pow, ← hz, map_mul]
  rfl

end Matrices
