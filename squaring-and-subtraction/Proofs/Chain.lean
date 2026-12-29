module

public import Proofs.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AMC
variable {a : ℕ → ℕ} {n i j k r : ℕ}

theorem Chain.take (h : Chain a r) (hi : i ≤ r) : Chain a i :=
  ⟨h.1,fun j hj => h.2 j (hj.trans_le hi)⟩

theorem Chain.pos (h : Chain a r) (hi : i ≤ r) : 0 < a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.1]
    | succ i =>
      obtain ⟨j,hj,k,hk,e⟩ := h.2 i hi
      have u := ih j (by omega) (by omega)
      have v := ih k (by omega) (by omega)
      rcases e with e|e <;> rw [e] <;> positivity

theorem Chain.append (h : Chain a r) (hj : j ≤ r) (hk : k ≤ r)
    (e : n = a j + a k ∨ n = a j * a k) :
    ∃ b, Chain b (r+1) ∧ (∀ l ≤ r, b l = a l) ∧ b (r+1) = n := by
  let b (i : ℕ) := if i ≤ r then a i else n
  have eq (i : ℕ) (hi : i ≤ r) : b i = a i := ite_eq_left hi
  have last : b (r+1) = n := ite_eq_right (by omega)
  refine ⟨b,⟨(eq 0 (Nat.zero_le _)).trans h.1,?_⟩,eq,last⟩
  intro i hi
  by_cases hr : i = r
  · subst i
    exact ⟨j,hj,k,hk,by rw [last,eq _ hj,eq _ hk]; exact e⟩
  obtain ⟨p,hp,q,hq,hs⟩ := h.2 i (by omega)
  exact ⟨p,hp,q,hq,by rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]; exact hs⟩

theorem Reaches.next (h : Reaches n r) : Reaches (n+1) (r+1) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,_,e⟩ := ha.append (le_refl _) (Nat.zero_le _) (.inl rfl)
  exact ⟨b,hb,by rw [e,ha.1]⟩

theorem Reaches.pad (h : Reaches n r) : Reaches n (r+1) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,_,e⟩ := ha.append (le_refl _) (Nat.zero_le _) (.inr rfl)
  exact ⟨b,hb,by rw [e,ha.1,mul_one]⟩

theorem Reaches.squares (h : Reaches n r) (k : ℕ) :
    Reaches (n^(2^k)) (r+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,_,e⟩ := ha.append (le_refl _) (le_refl _) (.inr rfl)
    exact ⟨b,hb,by rw [← Nat.add_assoc,e,he,pow_succ,pow_mul,sq]⟩

theorem exists_chain (hn : 0 < n) : ∃ r, Reaches n r := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0,fun _ => 1,⟨rfl,by simp⟩,rfl⟩
  | succ n _ ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨_,h.next⟩

theorem minimal (hn : 0 < n) : Reaches n (length n) := by
  classical
  unfold length
  rw [dite_eq_left (exists_chain hn)]
  exact Nat.find_spec _

theorem Reaches.le (h : Reaches n r) : length n ≤ r := by
  classical
  have ex : ∃ j, Reaches n j := ⟨r,h⟩
  unfold length
  rw [dite_eq_left ex]
  exact Nat.find_min' ex h

theorem big_square (hn : 1 < n) (k : ℕ) : 1 < n^(2^k) :=
  Nat.one_lt_pow (by positivity) hn

theorem log_square (hn : 1 < n) (k : ℕ) :
    Real.logb 2 (Real.logb 2 ((n^(2^k):ℕ):ℝ)) = k + Real.logb 2 (Real.logb 2 n) := by
  have hp := Real.logb_pos (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hn : (1:ℝ) < n)
  rw [Nat.cast_pow, Real.logb_pow]
  push_cast
  rw [Real.logb_mul (by positivity) hp.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

theorem padded_iff {x : ℝ} :
    x ∈ padded ↔ ∃ n r : ℕ, 1 < n ∧ Reaches n r ∧ x = (r:ℝ) - 1 - Real.logb 2 (Real.logb 2 n) := by
  constructor
  · rintro ⟨n,hn,k,rfl⟩
    have hr : Reaches n (length n + k) := by
      induction k with
      | zero => exact minimal (by omega)
      | succ k ih => exact ih.pad
    exact ⟨n,_,hn,hr,by rw [defect,Nat.cast_add]; ring⟩
  · rintro ⟨n,r,hn,h,rfl⟩
    exact ⟨n,hn,r-length n,by rw [Nat.cast_sub h.le,defect]; ring⟩

end AMC
