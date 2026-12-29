module

public import Proofs.Grid

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem powers {a : Module.End K V} {b : Module.End K W} {L : V →ₗ[K] W}
    (h : ∀ x, L (a x) = b (L x)) (n : ℕ) (x : V) :
    L ((a ^ n) x) = (b ^ n) (L x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

variable {p M : ℕ} [hp : Fact p.Prime] [NeZero (p : K)] [IsAlgClosed K]

theorem coeff_inv (i : Freq p M K) (f : Grid p M K) :
    coeff i (invOn (p^M) (A p M K) f) = invOn (p^M) (lamp _ p (root i)) (coeff i f) := by
  simp only [invOn,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,raw,cyc,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,powers (coeff_A i)]

theorem coeff_S (i : Freq p M K) (n : ℕ) (f : Grid p M K) :
    coeff i (S (A p M K) (P p M K) (invOn (p^M) (A p M K)) n f) =
      S (lamp _ p (root i)) (average _ K) (invOn (p^M) (lamp _ p (root i))) n (coeff i f) := by
  simp only [S,Module.End.mul_apply,coeff_P,powers (coeff_A i),coeff_inv]

theorem coeff_R (i : Freq p M K) (n : ℕ) (f : Grid p M K) :
    coeff i (R (A p M K) (P p M K) (invOn (p^M) (A p M K)) n f) =
      R (lamp _ p (root i)) (average _ K) (invOn (p^M) (lamp _ p (root i))) n (coeff i f) := by
  simp only [R,Module.End.mul_apply,coeff_P,powers (coeff_A i),coeff_inv]

variable (j : ℕ) (c : Bool)

omit [NeZero (p : K)] [IsAlgClosed K] in
theorem system_iff (w u v : ℤ_[p]) (x : V) (a b : Module.End K V) :
    x ∈ system M w u v j c a b ↔ b x=x ∧ (∑ i ∈ range (p^M), (a^(p^4))^i) x=0 ∧
    comparisons a b (invOn (p^M) a) x p (residue w M) (residue u M) (residue v M) j c := Iff.rfl

theorem grid_system (w u v : ℤ_[p]) (f : Grid p M K) :
    f ∈ system M w u v j c (A p M K) (P p M K) ↔
      ∀ i, coeff i f ∈ system M w u v j c (lamp _ p (root i)) (average _ K) := by
  have he (f g : Grid p M K) : f=g ↔ ∀ i, coeff i f = coeff i g :=
    ⟨fun h i => congrArg (coeff i) h,coeff_ext⟩
  have hh (i : Freq p M K) := powers (powers (coeff_A i) (p^4))
  have hs (i : Freq p M K) (n : ℕ) := powers (coeff_S i n)
  cases c <;> simp only [Bool.false_eq_true, false_implies, true_implies, and_true,system_iff,comparisons,he,coeff_P,
    LinearMap.sum_apply,map_sum,map_zero,hh,
    hs,coeff_R,coeff_S,forall_and]

end PadicBetti.Affine
