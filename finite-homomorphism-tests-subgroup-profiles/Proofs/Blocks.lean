module

public import Proofs.Probe

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Finset Classical

structure Block (Q : Type) [Group Q] (m : ℕ) where
  ι : Type
  [idx : Fintype ι]
  U : ι → Act Q
  killed : ∀ i, (U i).Killed m
  ind : ∀ i, (U i).Indec
attribute [instance] Block.idx

variable {Q I : Type} [Group Q] [Finite Q] [Fintype I] {m : ℕ}

namespace Block

def bound (X : Block Q m) := univ.sup (fun i => Nat.card (X.U i))
omit [Finite Q] in
lemma le (X : Block Q m) (i : X.ι) : Nat.card (X.U i) ≤ X.bound :=
  le_sup (f := fun i => Nat.card (X.U i)) (mem_univ i)

def empty (Q : Type) [Group Q] (m : ℕ) : Block Q m :=
  ⟨Empty, Empty.elim, fun i => Empty.elim i, fun i => Empty.elim i⟩

def join (X Y : Block Q m) : Block Q m :=
  ⟨X.ι ⊕ Y.ι,Sum.elim X.U Y.U,Sum.rec X.killed Y.killed,Sum.rec X.ind Y.ind⟩

def Gap (b : ℕ) (X Y : Block Q m) :=
  ∃ i : X.ι, b < Nat.card (X.U i) ∧ ∀ j, Nat.card (X.U i) ≠ Nat.card (Y.U j)

def Apart (b : ℕ) (X Y : Block Q m) := Gap b X Y ∨ Gap b Y X

omit [Finite Q] in
lemma Gap.join {X Y : Block Q m} {b : ℕ} (h : Gap b X Y) (Z : Block Q m)
    (hz : ∀ i, X.bound < Nat.card (Z.U i)) : Gap b (X.join Z) (Y.join Z) := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨Sum.inl i,hi,?_⟩
  rintro (j|j)
  · exact he j
  · exact ((X.le i).trans_lt (hz j)).ne

omit [Finite Q] in
lemma many_modules (h : ¬ Act.Bounded Q m) (b n : ℕ) :
    ∃ U : Fin n → Act Q, (∀ i, (U i).Killed m) ∧ (∀ i, (U i).Indec) ∧
      (∀ i, b < Nat.card (U i)) ∧ Function.Injective (fun i => Nat.card (U i)) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by intro i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U,hu,hi,hb,he⟩ := ih
    let d := univ.sup (fun i => Nat.card (U i))
    have hh : ∃ A : Act Q, A.Killed m ∧ A.Indec ∧ max b d < Nat.card A := by
      by_contra hn
      exact h ⟨max b d,fun A hk ha => le_of_not_gt fun h => hn ⟨A,hk,ha,h⟩⟩
    obtain ⟨A,hk,ha,hs⟩ := hh
    have hl (i) : Nat.card (U i) < Nat.card A := lt_of_le_of_lt
      ((le_sup (s := univ) (f := fun i => Nat.card (U i)) (mem_univ i)).trans
        (le_max_right b d)) hs
    refine ⟨Fin.cons A U,?_,?_,?_,?_⟩
    · exact Fin.cases hk hu
    · exact Fin.cases ha hi
    · exact Fin.cases ((le_max_left _ _).trans_lt hs) hb
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun hh => False.elim ((hl _).ne hh.symm)
    · exact fun hh => False.elim ((hl _).ne hh)
    · exact fun hh => congrArg Fin.succ (he hh)

variable (D : I → FG)

lemma twin (hm : m ≠ 0) (h : ¬ Act.Bounded Q m) (b : ℕ) :
    ∃ X Y : Block Q m, (∀ j, b < Nat.card (Y.U j)) ∧
      Gap b X Y ∧ measure D (Act.pi X.U) = measure D (Act.pi Y.U) := by
  let _ := Fintype.ofFinite (Probe Q D × Pr m)
  obtain ⟨U,hu,hi,hb,he⟩ := many_modules h b (Fintype.card (Probe Q D × Pr m)+1)
  obtain ⟨a,c,i,hix,hc,eq⟩ := collision_modules D hm U hu he (Fintype.card_fin _)
  let X (a) : Block Q m := ⟨Copies a,copies U a,fun j => hu j.1,fun j => hi j.1⟩
  exact ⟨X a,X c,fun j => hb j.1,⟨⟨i,0,hix⟩,hb i,fun j =>
    (hc j.1 (Nat.zero_lt_of_lt j.2.isLt)).ne'⟩,eq⟩

theorem crowd (hm : m ≠ 0) (h : ¬ Act.Bounded Q m) (b n : ℕ) :
    ∃ X : Fin (n+1) → Block Q m,
      (∀ i j, i ≠ j → Apart b (X i) (X j)) ∧
      ∀ i j, measure D (Act.pi (X i).U) = measure D (Act.pi (X j).U) := by
  induction n with
  | zero =>
    exact ⟨fun _ => empty Q m,fun i j h => False.elim (h (by omega)),fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Z,hZ,eZ⟩ := ih
    let d := max b (univ.sup (fun i => (Z i).bound))
    obtain ⟨X,Y,hy,⟨k,hk,hk'⟩,ex⟩ := twin D hm h d
    have le (i) : (Z i).bound ≤ d :=
      (le_sup (s := univ) (f := fun i => (Z i).bound) (mem_univ i)).trans (le_max_right _ _)
    have gap (i) : Gap b ((Z 0).join X) ((Z i).join Y) := by
      refine ⟨Sum.inr k,(le_max_left _ _).trans_lt hk,?_⟩
      rintro (j|j)
      · exact (((Z i).le j).trans (le i) |>.trans_lt hk).ne'
      · exact hk' j
    let F : Fin (n+1+1) → Block Q m := Fin.cons ((Z 0).join X) (fun i => (Z i).join Y)
    refine ⟨F,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hn => False.elim (hn rfl)
      · exact fun _ => Or.inl (gap _)
      · exact fun _ => Or.inr (gap _)
      · rename_i i j
        intro hn
        rcases hZ i j (fun e => hn (congrArg Fin.succ e)) with h|h
        · exact Or.inl (h.join Y fun k => (le i).trans_lt (hy k))
        · exact Or.inr (h.join Y fun k => (le j).trans_lt (hy k))
    have same (i) (p : Probe Q D) :
        measure D (Act.pi (F i).U) p =
          measure D (Act.pi (Z 0).U) p * measure D (Act.pi X.U) p := by
      cases i using Fin.cases with
      | zero => exact measure_pair D _ _ p
      | succ i =>
        change measure D (Act.pi (Sum.elim (Z i).U Y.U)) p = _
        rw [measure_pair,eZ i 0,ex]
    exact fun i j => funext fun p => (same i p).trans (same j p).symm

end Block
end TwoProfiles.Tests
