module

public import Matrices.Cofactor
public import Matrices.DiagonalShift
public import Matrices.ExtractPower
public import Matrices.PowerSplit
public import Matrices.PrimaryCount

@[expose] public section


namespace Matrices
open Polynomial Matrix
variable {K : Type} [Field K] {n m : ℕ}

def PrimaryDefect (m : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Prop :=
  ∃ (f : K[X]) (s : ℕ), f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree ∧
    A.charpoly = f^m ∧ s < m ∧ aeval A (f^s) = 0

def CoprimeSplit (p : K[X]) : Prop :=
  ∃ u v : K[X], u.Monic ∧ v.Monic ∧ IsCoprime u v ∧
    2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ p = u*v

theorem primary_line {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (i : Fin (n+1)) (h : PrimaryDefect m A) :
    (∃ f : K[X], f.Monic ∧ Irreducible f ∧ A.charpoly = f^m ∧
      ∀ t : K, f ∣ (A + single i i t).charpoly) ∧
    ∀ t : K, t ≠ 0 → CoprimeSplit (A + single i i t).charpoly := by
  obtain ⟨f,s,hf,hi,hk,hc,hs,ha⟩ := h
  have hd : f ∣ A.charmatrix.adjugate i i := by
    refine dvd_trans (dvd_pow_self f (Nat.sub_pos_of_lt hs).ne') ?_
    apply cofactor_dvd A (pow_ne_zero s hf.ne_zero) ha _ i i
    rw [hc, ← pow_add, Nat.add_sub_of_le hs.le]
  constructor
  · refine ⟨f,hf,hi,hc,fun t => ?_⟩
    rw [charpoly_add_single_diag, hc]
    exact dvd_sub (dvd_pow_self f (by omega)) (dvd_mul_of_dvd_right hd _)
  obtain ⟨a,g,ha',eg,hg,ng⟩ := extractPower hi (cofactor_monic A i).ne_zero hd
  have lt : (f^a*g).natDegree < (f^m).natDegree := by
    rw [← eg, ← hc, cofactor_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨am,dg⟩ := powerSplit_small hf.ne_zero ng lt
  intro t ht
  refine ⟨f^a, f^(m-a) - C t*g, hf.pow a, powerSplit_monic t hf dg,
    powerSplit_coprime am ht hg, ?_, ?_, ?_⟩
  · rw [natDegree_pow]
    exact hk.trans (Nat.le_mul_of_pos_left _ ha')
  · rw [powerSplit_natDegree t dg]
    exact hk.trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt am))
  · rw [charpoly_add_single_diag, hc, eg, powerSplit_identity f g t am.le]

theorem noncyclic_count (i : Fin (n+1))
    (S D : Finset (Matrix (Fin (n+1)) (Fin (n+1)) K)) (U : Finset K)
    (primary : ∀ A ∈ S, PrimaryDefect m A) (hn : ∀ t ∈ U, t ≠ 0)
    (target : ∀ A ∈ S, ∀ t ∈ U, CoprimeSplit (A + single i i t).charpoly →
      A + single i i t ∈ D) :
    S.card * U.card ≤ D.card :=
  primary_shift_count i m S D U (fun A h => (primary_line i (primary A h)).1)
    (fun A h t ht => target A h t ht ((primary_line i (primary A h)).2 t (hn t ht)))
end Matrices
