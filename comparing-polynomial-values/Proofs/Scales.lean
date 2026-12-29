module

public import Proofs.Residue
import Mathlib.Tactic.Linarith

/-! Arbitrary gaps are amplified before a scale is chosen. The old
comparisons must survive any subsequent *function* of their budget. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

def Generated (a : ℕ → ℕ) (j : ℕ) := AddSubmonoid.closure (a '' Set.Iio j)

def ObstructionFree (a : ℕ → ℕ) (m : ℕ) :=
  ∀ j, 0 < j → j < m → a j ∉ Generated a j

def Sizes (a : ℕ → ℕ) (m N : ℕ) :=
  0 < N ∧ ∀ j < m, 0 < a j ∧ a j < N

variable {a : ℕ → ℕ} {m s x N q H L : ℕ} {e r : ℤ} {W : ℤ[X]}

lemma separator (sz : Sizes a (m+1) N) (hm : 0 < m) (ob : ObstructionFree a (m+1)) :
    ∃ W : ℤ[X], W.Monic ∧ W.coeff 0 = 1 ∧ (∀ i, N ≤ i → Pos (W^i)) ∧
      (∀ j < m, Pos (W^a j)) ∧ ¬Pos (W^a m) := by
  let S := {i : ℕ | i ∈ Generated a m ∨ a m < i}
  have hs : Numerical S := by
    refine ⟨.inl (AddSubmonoid.zero_mem _),?_,N,sz.1,fun k hk =>
      .inr ((sz.2 m (by omega)).2.trans_le hk)⟩
    rintro u (hu|hu) v (hv|hv)
    · exact .inl ((Generated a m).add_mem hu hv)
    all_goals exact .inr (by omega)
  obtain ⟨W,hw,eq,_,_,hp⟩ := monic_semigroup hs
  have E (i : ℕ) : Pos (W^i) ↔ i ∈ S := by
    change i ∈ expSet W ↔ _
    rw [hp]
  refine ⟨W,hw,eq,fun i hi => (E i).mpr (.inr ((sz.2 m (by omega)).2.trans_le hi)),?_,?_⟩
  · intro j hj
    exact (E _).mpr (.inl (AddSubmonoid.subset_closure ⟨j,hj,rfl⟩))
  intro h
  rcases (E _).mp h with hb|hb
  · exact ob m hm (by omega) hb
  omega

lemma ready_one (N : ℕ) (e : ℤ) (hq : 0 < q) :
    ∃ H s x : ℕ, 2 ≤ x ∧ x^N ≤ tower (s+H) ∧ Stock N H s (x:ℤ) ∧ Anchor q 1 e x := by
  let x := 1+2*q
  have h : 2 ≤ x := by unfold x; omega
  let H := x^(2*N+1)
  have ex : x ≤ H := Nat.le_self_pow (by omega) _
  have hx : x^N ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨H,0,x,h,hx.trans (by simpa using tower_strict.id_le H),?_,?_⟩
  · refine ⟨⟨x,0,(Easy.nat x 0).mono le_rfl ex,Easy.zero _ _,by ring⟩,?_⟩
    intro i _ hi
    have low : 1 ≤ x^i := Nat.one_le_pow _ _ (by omega)
    have top : x^i ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
    have c := (Easy.nat (x^i-1) 0).mono le_rfl (show x^i-1 ≤ H by omega)
    simpa [Nat.cast_sub low] using c
  · unfold Anchor
    apply Int.ModEq.mul_right
    rw [Int.modEq_iff_dvd]
    exact ⟨-2,by unfold x; push_cast; ring⟩

lemma Stock.enlarge {x : ℤ} (h : Stock N H s x) {T : ℕ} (ht : H ≤ T) : Stock N T s x := by
  obtain ⟨⟨p,z,hp,hz,eq⟩,high⟩ := h
  exact ⟨⟨p,z,hp.mono le_rfl ht,hz.mono le_rfl ht,eq⟩,
    fun i hi hu => (high i hi hu).mono le_rfl ht⟩

lemma grow {P : ℤ[X]} (hp : P.Monic) (hd : 0 < P.natDegree) (N : ℕ) :
    ∀ᶠ t : ℕ in atTop, (input P t:ℤ) = P.eval (tower t : ℤ) ∧
      2 ≤ input P t ∧ (input P t)^N ≤ tower (t+(P.natDegree+1)*N+1) := by
  filter_upwards [poly_bounds hp hd,eventually_ge_atTop 5] with t ht h5
  have tl : t ≤ tower t := tower_strict.id_le t
  have hh := Nat.le_self_pow hd.ne' (tower t)
  have lo : 2 ≤ input P t := by have := ht.2.1; omega
  refine ⟨Int.toNat_of_nonneg ht.1.le,lo,?_⟩
  rw [add_assoc t,tower_add]
  have upper : input P t ≤ tower t ^ (P.natDegree+1) := by
    rw [pow_succ,mul_comm]
    exact ht.2.2.1.trans (Nat.mul_le_mul_right _ (by omega))
  refine (Nat.pow_le_pow_left upper N).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _ |>.trans Nat.lt_two_pow_self.le)

def allowance (K B : ℕ) := K+B+K+2
def ahead (H K : ℕ) (F : ℕ → ℕ) (B : ℕ) := H + F (allowance K B) + fee (F (allowance K B))

lemma Sizes.take (sz : Sizes a (m+1) N) : Sizes a m N :=
  ⟨sz.1,fun i hi => sz.2 i (by omega)⟩

end PolyPowers
