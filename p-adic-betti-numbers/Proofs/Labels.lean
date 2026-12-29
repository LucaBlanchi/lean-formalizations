module

public import Proofs.Program
public import Proofs.Affine

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ} [hp : Fact p.Prime] {A : ℕ → ℕ} {S : Set ℕ}

theorem digits_zero (hA : StrictMono A) (c : ℤ) {F : ℕ → Prop} (h : ∀ i, ¬ F i) :
    digits p hA c F = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [digits_residue,map_zero]
  have e : trunc p A c F n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [trunc,h,ih]
  simp [e]

theorem finite_difference (hA : StrictMono A) (c : ℤ) {F H : ℕ → Prop}
    (N : ℕ) (h : ∀ i ≥ N, F i ↔ H i) :
    ∃ z : ℤ, digits p hA c F - digits p hA c H = (z : ℤ_[p]) := by
  let z := trunc p A c F N - trunc p A c H N
  have he (n : ℕ) (hn : N ≤ n) : trunc p A c F n - trunc p A c H n = z := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [trunc, trunc, h n hn, add_sub_add_right_eq_sub, ih]
  refine ⟨z,PadicInt.ext_of_toZModPow.mp ?_⟩
  intro n
  rw [map_sub,digits_residue,digits_residue,map_intCast,
    ← trunc_residue p hA c F (Nat.le_max_left n N) (hA.id_le n),
    ← trunc_residue p hA c H (Nat.le_max_left n N) (hA.id_le n),
    ← Int.cast_sub, he _ (Nat.le_max_right n N)]

def primary (i : ℕ) := (Nat.unpair i).1

def includeThrough (S : Set ℕ) (i : ℕ) :=
  if h : S.Finite then h.toFinset else (Finset.range (i+1)).filter fun q => q ∈ S

def labels (p : ℕ) (S : Set ℕ) (i : ℕ) : Finset ℕ :=
  (insert (primary i) (includeThrough S i)).filter fun q =>
    q.Prime ∧ q ≠ p ∧ (if q ∈ S then 0 ∉ S ∧ primary i = 0 else primary i = q)

omit hp in
theorem labels_good (i : ℕ) (q : ℕ) (h : q ∈ labels p S i) : q.Prime ∧ q ≠ p := by
  rw [labels,Finset.mem_filter] at h
  exact ⟨h.2.1,h.2.2.1⟩

omit hp in
theorem labels_zero (i : ℕ) : 0 ∉ labels p S i := fun h => (labels_good i _ h).1.ne_zero rfl

omit hp in
theorem outsider_labels {q : ℕ} (hq : q.Prime ∧ q ≠ p) (h : q ∉ S) (i : ℕ) :
    q ∈ labels p S i ↔ primary i = q := by
  rw [labels, Finset.mem_filter, ite_eq_right h]
  exact ⟨fun e => e.2.2.2, fun e => ⟨Finset.mem_insert.mpr (.inl e.symm),hq.1,hq.2,e⟩⟩

omit hp in
theorem insider_labels {q : ℕ} (hq : q.Prime ∧ q ≠ p) (h : q ∈ S) (h0 : 0 ∉ S)
    (i : ℕ) (hi : S.Finite ∨ q ≤ i) :
    q ∈ labels p S i ↔ primary i = 0 := by
  have hm : q ∈ includeThrough S i := by
    unfold includeThrough
    split
    · simpa using h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.resolve_left (by assumption))), h⟩
  rw [labels, Finset.mem_filter, ite_eq_left h]
  exact ⟨fun e => e.2.2.2.2, fun e => ⟨Finset.mem_insert.mpr (.inr hm),hq.1,hq.2,h0,e⟩⟩

omit hp in
theorem labels_empty {q : ℕ} (h : q ∈ S) (h0 : 0 ∈ S) (i : ℕ) : q ∉ labels p S i := by
  simp [labels,h,h0]

abbrev Outside (p : ℕ) (S : Set ℕ) := {q : ℕ // GoodChar p q ∧ q ∉ S}

omit hp in
theorem primary_visits : Visits (fun q : Outside p S => fun i => primary i = q.val) := by
  intro i N
  refine ⟨Nat.pair i.val N,Nat.right_le_pair _ _,fun j => ?_⟩
  change primary (Nat.pair i.val N) = j.val ↔ j = i
  rw [primary,Nat.unpair_pair]
  exact ⟨fun h => Subtype.ext h.symm,fun h => by rw [h]⟩

end PadicBetti
