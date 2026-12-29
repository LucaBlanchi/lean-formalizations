module

public import Proofs.Projection
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace JSJLocal

open Matrix Minors

variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq F] {s p : ℕ}

def triangles (e : I → Fin 3 → F) : Matrix I F ℤ :=
  Matrix.of (fun i a => dot (some (e i 0)) a - dot (some (e i 1)) a + dot (some (e i 2)) a)

omit [Fintype F] [Fintype I] in
theorem triangles_good (e : I → Fin 3 → F) : Boundary 2 1 (triangles e) := by
  refine ⟨fun i j => if j = 0 then e i 0 else e i 2,
    fun i j => if j = 0 then some (e i 1) else none, ?_, ?_⟩
  · intro i j _
    fin_cases j <;> simp
  · intro i f
    rw [Fin.sum_univ_two]; simp [triangles, dot]

omit [Fintype I] in
theorem triangles_eval (e : I → Fin 3 → F) (a : F → ℤ) (i : I) :
    (triangles e *ᵥ a) i = a (e i 0) - a (e i 1) + a (e i 2) := by
  simp [triangles, dot, mulVec, dotProduct, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- Integral test vectors Yᵢ with diagonal pairings over the residue field
force a strict bound p^s < 2^m for a nonempty support of size m. -/
theorem triangle_bound [Fact p.Prime] [Nonempty I]
    (e : I → Fin 3 → F) (Y : Fin s → I → ℤ)
    (test : (I → ℤ) →+ (Fin s → ZMod p))
    (hY : ∀ i, (p : ℤ) • Y i ∈ LinearMap.range (triangles e).mulVecLin)
    (ht : ∀ u ∈ LinearMap.range (triangles e).mulVecLin, test u = 0)
    (hoff : ∀ i j, i ≠ j → test (Y i) j = 0)
    (hon : ∀ i, test (Y i) i ≠ 0) :
    p ^ s < 2 ^ Fintype.card I := by
  let c := fun (t : Fin s → ZMod p) (j : Fin s) => (t j / test (Y j) j).val
  let u := fun t => ∑ j : Fin s, c t j • Y j
  have H (t : Fin s → ZMod p) : test (u t) = t := by
    funext j
    simp only [u, map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [c, div_mul_cancel₀ _ (hon j)]
    · intro i _ h
      rw [hoff i j h, mul_zero]
    · simp
  have h := torsion_card (triangles_good e) u (q := (p:ℤ))
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (fun t => by
      unfold u
      rw [Finset.smul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [smul_comm]
      exact (LinearMap.range (triangles e).mulVecLin).toAddSubmonoid.nsmul_mem (hY i) _)
    (fun x y h => by
      have hh := ht _ h
      rw [map_sub, H, H] at hh
      exact sub_eq_zero.mp hh)
  simpa only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using h

end JSJLocal
