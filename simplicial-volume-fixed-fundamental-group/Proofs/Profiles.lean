module

public import Proofs.Answer
public import Mathlib.Data.Set.Countable

@[expose] public section

namespace DenseSpectrum

noncomputable section

open scoped Classical

abbrev Path := ℕ → Bool
abbrev Code := ℕ × (Σ k : ℕ, Fin k → Bool)

def decode : ℕ → Code := Classical.choose (exists_surjective_nat Code)

theorem onto : Function.Surjective decode := Classical.choose_spec (exists_surjective_nat Code)

def reciprocal (n : ℕ) := ((n:ℝ) + n)⁻¹

theorem reciprocal_le (n : ℕ) : reciprocal n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn,reciprocal]
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact inv_le_one_of_one_le₀ (by linarith)

def reads (a : Code) (x : Path) := ∀ j : Fin a.2.1, x j.val = a.2.2 j

def coding (x : Path) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
  if reads (decode (n-1)) x then reciprocal (decode (n-1)).1 else 0

def paths (x : Path) : Profile where
  seq := coding x
  zero := by simp [coding]
  lo := by
    intro n
    unfold coding reciprocal
    split_ifs <;> positivity
  hi := by
    intro n
    unfold coding
    split_ifs <;> first | exact reciprocal_le _ | exact zero_le_one

theorem isolate (s : Finset Path) (x : Path) :
    ∃ k : ℕ, ∀ y ∈ s, y ≠ x → ∃ j < k, y j ≠ x j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases h : a = x
    · exact ⟨k,by subst a; simpa using hk⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine ⟨max (j+1) k,?_⟩
    intro y hy he
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨j,by omega,hj⟩
    obtain ⟨i,hi,h'⟩ := hk y hy he
    exact ⟨i,by omega,h'⟩

theorem isolate_position (s : Finset Path) (x : Path) (n : ℕ) :
    ∃ i, (paths x).seq i = reciprocal n ∧ ∀ y ∈ s, y ≠ x → (paths y).seq i = 0 := by
  obtain ⟨k,hk⟩ := isolate s x
  let c : Code := (n,⟨k,fun j => x j.val⟩)
  obtain ⟨i,hi⟩ := onto c
  have he (y : Path) : (paths y).seq (i+1) = if reads c y then reciprocal n else 0 := by
    simp [paths,coding,hi,c]
  refine ⟨i+1,?_,?_⟩
  · rw [he,ite_eq_left_iff]
    exact fun h => (h (fun _ => rfl)).elim
  · intro y hy hne
    obtain ⟨j,hj,h⟩ := hk y hy hne
    rw [he]
    split
    · rename_i h'
      exact (h (h' ⟨j,hj⟩)).elim
    · rfl

end
end DenseSpectrum
