module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Basic

@[expose] public section
open Function
namespace SpectralRadii.Blocks
noncomputable section
variable (L : ℕ → ℕ)

def start : ℕ → ℕ
  | 0 => 0
  | k+1 => start k + 2^(L k)

theorem strict : StrictMono (start L) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem above (i : ℕ) : ∃ k, i < start L (k+1) :=
  ⟨i,lt_of_lt_of_le (Nat.lt_succ_self _) ((strict L).id_le _)⟩

def row (i : ℕ) := Nat.find (above L i)

theorem bounds (i) : start L (row L i) ≤ i ∧ i < start L (row L i + 1) := by
  refine ⟨?_,Nat.find_spec (above L i)⟩
  cases h : row L i with
  | zero => simp [start]
  | succ k =>
    have hk : k < Nat.find (above L i) := by change k < row L i; omega
    exact le_of_not_gt (Nat.find_min (above L i) hk)

theorem monotone_row : Monotone (row L) := by
  intro i j h
  exact Nat.find_min' (above L i) (h.trans_lt (bounds L j).2)

def binary (k) : (Fin (L k) → Bool) ≃ Fin (2^(L k)) :=
  Fintype.equivFinOfCardEq (by simp)

def encode (k : ℕ) (u : Fin (L k) → Bool) : ℕ := start L k + (binary L k u).val

theorem inj (k) : Injective (encode L k) := by
  intro a b he
  exact (binary L k).injective (Fin.ext (Nat.add_left_cancel he))

theorem row_encode (k) (u : Fin (L k) → Bool) : row L (encode L k u) = k := by
  have b := bounds L (encode L k u)
  have he : encode L k u < start L (k+1) := by
    rw [start,encode]
    exact Nat.add_lt_add_left (binary L k u).isLt _
  have lt1 := (strict L).lt_iff_lt.mp (b.1.trans_lt he)
  have lt2 := (strict L).lt_iff_lt.mp
    (lt_of_le_of_lt (show start L k ≤ encode L k u from Nat.le_add_right _ _) b.2)
  omega

def bits (i : ℕ) : Fin (L (row L i)) → Bool :=
  (binary L _).symm ⟨i - start L (row L i),by
    obtain ⟨h,h'⟩ := bounds L i
    rw [start] at h'
    omega⟩

theorem recover (i) : encode L (row L i) (bits L i) = i := by
  unfold bits encode
  rw [Equiv.apply_symm_apply]
  exact Nat.add_sub_of_le (bounds L i).1

theorem unique {i j} (h : row L i = row L j) (hb : List.ofFn (bits L i) = List.ofFn (bits L j)) :
    i = j := by
  have eq (k k') (u : Fin (L k) → Bool) (v : Fin (L k') → Bool) (e : k = k')
      (he : List.ofFn u = List.ofFn v) : encode L k u = encode L k' v := by
    subst k'
    rw [List.ofFn_injective he]
  exact (recover L i).symm.trans ((eq _ _ _ _ h hb).trans (recover L j))

end
end SpectralRadii.Blocks
