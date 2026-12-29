module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith

@[expose] public section
open Matrix
namespace JSJLocal.Minors

variable {n : ℕ}

/-- An elementary contribution has at most one positive and one negative unit. -/
def Atom (v : Fin n → ℤ) := (∀ j, |v j| ≤ 1) ∧
  (∀ i j, v i = 1 → v j = 1 → i = j) ∧
  (∀ i j, v i = -1 → v j = -1 → i = j)

theorem Atom.restrict {r : ℕ} {v : Fin n → ℤ} (h : Atom v)
    {f : Fin r → Fin n} (hf : Function.Injective f) : Atom (fun i => v (f i)) :=
  ⟨fun _ => h.1 _,fun _ _ hp hq => hf (h.2.1 _ _ hp hq),
    fun _ _ hp hq => hf (h.2.2 _ _ hp hq)⟩

theorem Atom.single {v : Fin n → ℤ} (h : Atom v) (s : ∑ j, v j ≠ 0) :
    ∃ j, ∀ k, k ≠ j → v k = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ i, v i = 0 from
    fun e => s (Finset.sum_eq_zero fun i _ => e i))
  refine ⟨j,fun k hkj => ?_⟩
  by_contra hk
  have dj := abs_le.mp (h.1 j)
  have dk := abs_le.mp (h.1 k)
  have rel : v j + v k = 0 := by
    have := mt (show v k = 1 ∧ v j = 1 → k = j from fun t => h.2.1 k j t.1 t.2) hkj
    have := mt (show v k = -1 ∧ v j = -1 → k = j from fun t => h.2.2 k j t.1 t.2) hkj
    omega
  apply s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj,Finset.mem_univ k⟩)]
  have he : ∑ i ∈ (Finset.univ.erase j).erase k, v i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have ik := (Finset.mem_erase.mp hi).1
    have ij := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have := abs_le.mp (h.1 i)
    have := mt (show v i = 1 ∧ v j = 1 → i = j from fun t => h.2.1 i j t.1 t.2) ij
    have := mt (show v i = -1 ∧ v j = -1 → i = j from fun t => h.2.2 i j t.1 t.2) ij
    have := mt (show v i = 1 ∧ v k = 1 → i = k from fun t => h.2.1 i k t.1 t.2) ik
    have := mt (show v i = -1 ∧ v k = -1 → i = k from fun t => h.2.2 i k t.1 t.2) ik
    omega
  rw [he,add_zero,rel]

theorem balanced (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n)
    (h : ∀ i, ∑ j, M i j = 0) : M.det = 0 := by
  have z : M *ᵥ 1 = 0 := by
    ext i
    simpa [mulVec, dotProduct] using h i
  have g := congrArg (fun y => M.adjugate *ᵥ y) z
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at g
  simpa using congrFun g ⟨0,hn⟩

theorem unimodular (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, Atom (M i)) :
    |M.det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases b : ∀ i, ∑ j, M i j = 0
    · simp [balanced M (Nat.succ_pos n) b]
    obtain ⟨i,hi⟩ := not_forall.mp b
    obtain ⟨j,hj⟩ := (h i).single hi
    rw [det_succ_row M i,Finset.sum_eq_single j]
    · rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have h' := ih (M.submatrix i.succAbove j.succAbove)
        (fun k => (h (i.succAbove k)).restrict Fin.succAbove_right_injective)
      exact (mul_le_mul_of_nonneg_right ((h i).1 j) (abs_nonneg _)).trans (by simpa using h')
    · intro k _ hkj; rw [hj k hkj,mul_zero,zero_mul]
    · simp

end JSJLocal.Minors
