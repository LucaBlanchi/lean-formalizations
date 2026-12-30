module
public import Proofs.Wilson.Basis

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

theorem irreducible_pair (hl : L ≠ 0) {x y : K × K}
    (h : ∀ z, L (det x z) = L (det y z)) : x = y := by
  by_contra he
  obtain ⟨t,ht⟩ := nonzero hl
  obtain ⟨z,rfl⟩ := det_sur (sub_ne_zero.mpr he) t
  apply ht
  rw [show det (x-y) z = det x z - det y z by simp [det]; ring,map_sub,h,sub_self]

theorem same_poly (hl : L ≠ 0) (R : (K × K) ≃ₗ[F] (K × K))
    (h : ∀ x y, bracket (net L b) (R x) (R y) = bracket (net L a) x y)
    (P : Polynomial F) (hp : Polynomial.aeval a P = 0) : Polynomial.aeval b P = 0 := by
  have e (x y : K × K) : L (det (R x) (R y)) = L (det x y) :=
    by simpa only [fst] using DFunLike.congr_fun (h x y) (1,0)
  have f (x y : K × K) : L (b * det (R x) (R y)) = L (a * det x y) :=
    by simpa only [snd] using DFunLike.congr_fun (h x y) (0,1)
  have mul (c : K) (x y : K × K) : det (c • x) y = c * det x y := by
    simp [det]; ring
  have inter (x : K × K) : R (a • x) = b • R x := by
    apply irreducible_pair hl
    intro z
    obtain ⟨y,rfl⟩ := R.surjective z
    rw [e,mul,mul,f]
  have step (x : K × K) (i : ℕ) : R (a^i • x) = b^i • R x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ' b,mul_smul,inter,ih,mul_smul]
  obtain ⟨x,hx⟩ := R.surjective (1,0)
  have he : R (Polynomial.aeval a P • x) = Polynomial.aeval b P • R x := by
    rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,Finset.sum_smul,
      Finset.sum_smul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_assoc,map_smul,step,smul_assoc]
  rw [hp,zero_smul,map_zero,hx] at he
  simpa using congrArg Prod.fst he.symm


def fits (L : Dual F K) (a b : K) (T : Module.End F (Dual F (F × F))) :=
  ∃ P : (K × K) ≃ₗ[F] (K × K), ∀ x y, T (bracket (net L a) (P x) (P y)) =
    bracket (net L b) x y

theorem root {c : K} (hl : L ≠ 0) {T : Module.End F (Dual F (F × F))}
    (u : fits L a b T) (v : fits L a c T) : Polynomial.aeval c (minpoly F b) = 0 := by
  obtain ⟨P,hP⟩ := u
  obtain ⟨Q,hQ⟩ := v
  apply same_poly hl (P.trans Q.symm) _ _ (minpoly.aeval F b)
  intro x y
  rw [← hQ,← hP]
  simp

end WordTests.Wilson
