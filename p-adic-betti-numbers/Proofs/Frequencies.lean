module

public import Proofs.System
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

abbrev Freq (p M : ℕ) (K : Type) [Field K] := Σ i : Fin (M+1), ↥(primitiveRoots (p^i.val) K)

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

def root (i : Freq p M K) : K := i.snd.val

omit hp in
theorem prim (i : Freq p M K) : IsPrimitiveRoot (root i) (p^i.fst.val) :=
  isPrimitiveRoot_of_mem_primitiveRoots i.snd.property

theorem inj : Function.Injective (root (p := p) (M := M) (K := K)) := by
  intro i j h
  have e : p^i.fst.val=p^j.fst.val := by rw [(prim i).eq_orderOf,h,(prim j).eq_orderOf]
  apply Sigma.subtype_ext (Fin.ext (Nat.pow_right_injective hp.out.two_le e))
  exact h

theorem sum_phi (M : ℕ) : ∑ i ∈ range (M+1), Nat.totient (p^i) = p^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.totient_prime_pow_succ hp.out]
    have e : p^M + p^M*(p-1) = p^M*((p-1)+1) := by ring
    rw [e,Nat.sub_add_cancel hp.out.pos,pow_succ]

variable (p M K)

omit hp in
theorem sizes [NeZero (p : K)] [IsAlgClosed K] (i : ℕ) :
    Fintype.card ↥(primitiveRoots (p^i) K) = Nat.totient (p^i) := by
  obtain ⟨_,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p^i)
  rw [Fintype.card_coe,h.card_primitiveRoots]

theorem freq_card [NeZero (p : K)] [IsAlgClosed K] :
    Fintype.card (Freq p M K) = p^M := by
  rw [Fintype.card_sigma]
  simp_rw [sizes,Fin.sum_univ_eq_sum_range (fun i => Nat.totient (p^i)),sum_phi]

omit hp in
theorem filtered_card [NeZero (p : K)] [IsAlgClosed K] (ok : ℕ → Prop) :
    Fintype.card {i : Freq p M K // ok i.fst.val} =
      ∑ n ∈ range (M+1), if ok n then Nat.totient (p^n) else 0 := by
  rw [Fintype.card_subtype,card_filter,Fintype.sum_sigma]
  have e (i : Fin (M+1)) :
      (∑ _ : ↥(primitiveRoots (p^i.val) K), if ok i.val then (1:ℕ) else 0) =
        if ok i.val then Nat.totient (p^i.val) else 0 := by
    by_cases h : ok i.val <;> simp only [h,↓reduceIte,sum_const,card_univ,sizes,
      smul_eq_mul,mul_one,mul_zero]
  exact (sum_congr rfl fun i _ => e i).trans
    (Fin.sum_univ_eq_sum_range (fun i => if ok i then Nat.totient (p^i) else 0) _)

variable {p M K}

def wave (i : Freq p M K) : ZMod (p^M) → K := fun y => root i ^ y.val

theorem wave_translate (i : Freq p M K) (y : ZMod (p^M)) (n : ℕ) :
    wave i (y+n) = root i ^ n * wave i y := by
  unfold wave
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ (((prim i).pow_eq_one_iff_dvd (p^M)).mpr
    (pow_dvd_pow p (Nat.le_of_lt_succ i.fst.isLt)))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,add_comm]

theorem independent :
    LinearIndependent K (wave (p := p) (M := M) (K := K)) := by
  apply (rotate (p^M) K).eigenvectors_linearIndependent' root inj
  intro i
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  constructor
  · funext y
    simpa [rotate] using wave_translate i y 1
  · intro h
    simpa [wave] using congrFun h 0

def transform (p M : ℕ) (K : Type) [Field K] [Fact p.Prime] [NeZero (p : K)] [IsAlgClosed K] :
    (Freq p M K → K) ≃ₗ[K] (ZMod (p^M) → K) :=
  LinearEquiv.ofBijective (Fintype.linearCombination K wave) (by
    have h := linearIndependent_iff_injective_fintypeLinearCombination.mp
      (independent (p := p) (M := M) (K := K))
    exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi,Module.finrank_pi,freq_card,ZMod.card])).mp h⟩)

end PadicBetti.Affine
