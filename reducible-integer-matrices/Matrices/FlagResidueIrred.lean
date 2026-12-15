module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


namespace Matrices
open Polynomial
variable {n r p : ℕ} [Fact p.Prime]

theorem distinct_roots_bound {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hf : f.Monic) (v : Fin n → L) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) f = 0) : n ≤ f.natDegree ∧
      (f.natDegree = n → ∀ x : L, aeval x f = 0 → ∃ i, v i = x) := by
  classical
  let g := f.map (algebraMap K L)
  have he (x : L) : x ∈ g.roots.toFinset ↔ aeval x f = 0 := by
    rw [Multiset.mem_toFinset,mem_roots (hf.map _).ne_zero,IsRoot.def,eval_map,aeval_def]
  have hs : Finset.univ.image v ⊆ g.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (he _).mpr (hr i)
  have hc : g.roots.toFinset.card ≤ f.natDegree :=
    g.roots.toFinset_card_le.trans ((card_roots' _).trans (hf.natDegree_map _).le)
  have hi : (Finset.univ.image v).card = n := by
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  refine ⟨hi.symm.le.trans ((Finset.card_le_card hs).trans hc),?_⟩
  intro hd x hx
  have hh := Finset.eq_of_subset_of_card_le hs (hc.trans (hd.trans hi.symm).le)
  have hm := (he x).mpr hx
  rw [← hh,Finset.mem_image] at hm
  exact ⟨_,hm.choose_spec.2⟩

theorem irreducible_finRotate (hn : 0 < n) (f : (ZMod p)[X]) (hf : f.Monic)
    (hd : f.natDegree = n) (v : Fin n → AlgebraicClosure (ZMod p)) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) f = 0)
    (hc : ∀ i, v (finRotate n i) = v i ^ p) : Irreducible f := by
  cases n with
  | zero => omega
  | succ k =>
    let g := minpoly (ZMod p) (v 0)
    have hi : IsIntegral (ZMod p) (v 0) := ⟨f,hf,hr 0⟩
    have hg : ∀ i, aeval (v i) g = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => exact minpoly.aeval _ _
      | succ i ih =>
        have he : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
        have h := aeval_algHom_apply
          (FiniteField.frobeniusAlgHom (ZMod p) (AlgebraicClosure (ZMod p))) (v i.castSucc) g
        rw [FiniteField.frobeniusAlgHom_apply, ZMod.card,ih,map_zero,← hc,he] at h
        exact h
    have hdeg := (distinct_roots_bound g (minpoly.monic hi) v hv hg).1
    have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hf
      (minpoly.dvd _ _ (hr 0)) (hd.le.trans hdeg)
    rw [he]
    exact minpoly.irreducible hi

theorem charpoly_irreducible_finRotate {A : Matrix (Fin n) (Fin n) ℤ} (hn : 0 < n)
    (v : Fin n → AlgebraicClosure (ZMod p)) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) (A.map (Int.castRingHom (ZMod p))).charpoly = 0)
    (hc : ∀ i, v (finRotate n i) = v i ^ p) :
    Irreducible (A.map (Int.castRingHom ℚ)).charpoly := by
  rw [Matrix.charpoly_map, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast A.charpoly_monic.isPrimitive]
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ A.charpoly_monic
  rw [← Matrix.charpoly_map]
  exact irreducible_finRotate hn _ (Matrix.charpoly_monic _) (by simp) v hv hr hc

theorem cyclic_diagonal_irreducible (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ)
    (v : (Σ i, Fin (m i)) → AlgebraicClosure (ZMod p)) (hv : Function.Injective v)
    (hr : ∀ i j, aeval (v ⟨i,j⟩) ((A i).map (Int.castRingHom (ZMod p))).charpoly = 0)
    (hc : ∀ i j, v ⟨i,finRotate (m i) j⟩ = v ⟨i,j⟩ ^ p) :
    let f := fun i => ((A i).map (Int.castRingHom ℚ)).charpoly
    (∀ i, Irreducible (f i)) ∧ Pairwise (fun i j => IsCoprime (f i) (f j)) := by
  intro f
  have hi (i) : Function.Injective (fun a : Fin (m i) => v ⟨i,a⟩) := by
    intro a b h
    simpa using hv h
  have hf (i) : Irreducible (f i) :=
    charpoly_irreducible_finRotate (A := A i) (hm i) _ (hi i) (hr i) (hc i)
  refine ⟨hf,fun i j hij => (hf i).coprime_iff_not_dvd.mpr fun h => ?_⟩
  have he : f j = f i := eq_of_monic_of_dvd_of_natDegree_le (Matrix.charpoly_monic _)
    (Matrix.charpoly_monic _) h (natDegree_le_of_dvd
      ((hf i).associated_of_dvd (hf j) h).symm.dvd (hf i).ne_zero)
  simp only [f, Matrix.charpoly_map] at he
  have hZ := Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective he
  let a : Fin (m i) := ⟨0,hm i⟩
  have hx : aeval (v ⟨i,a⟩) ((A j).map (Int.castRingHom (ZMod p))).charpoly = 0 := by
    rw [Matrix.charpoly_map,hZ,← Matrix.charpoly_map]
    exact hr i a
  obtain ⟨b,hb⟩ := (distinct_roots_bound _ (Matrix.charpoly_monic _) _ (hi j) (hr j)).2
    (by simp) _ hx
  exact hij (congrArg Sigma.fst (hv hb).symm)

end Matrices
