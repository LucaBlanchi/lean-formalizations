module
public import Proofs.Paths

@[expose] public section
open List
namespace SpectralRadii
variable {P : Type*} [Group P]

def Reduced (s : Letter → P) (w : List Letter) : Prop :=
  (∀ i ∈ w, s i ≠ 1) ∧ w.IsChain (· ≠ ·)

/-- A marking of a tree by distinct involutions and any number of idle labels. -/
structure TreeMarking (s : Letter → P) : Prop where
  invol : ∀ i, s i * s i = 1
  unique : ∀ a b, Reduced s a → Reduced s b → disp s a = disp s b → a = b

namespace TreeMarking
variable {s : Letter → P} (T : TreeMarking s)
include T

theorem reduce (w : List Letter) : ∃ a, a <+ w ∧ Reduced s a ∧ disp s a = disp s w := by
  induction w with
  | nil => exact ⟨[],Sublist.refl _, by simp [Reduced],rfl⟩
  | cons i l ih =>
    obtain ⟨a,hs,hr,he⟩ := ih
    rw [disp_cons,← he]
    by_cases hi : s i = 1
    · exact ⟨a,hs.cons i,hr,by rw [hi,one_mul]⟩
    cases a with
    | nil => exact ⟨[i],hs.cons_cons i, by simp [Reduced,hi],rfl⟩
    | cons j a =>
      by_cases hij : i = j
      · subst j
        refine ⟨a,((sublist_cons_self _ _).trans hs).cons i,?_,?_⟩
        · exact ⟨fun z hz => hr.1 z (mem_cons_of_mem _ hz),hr.2.tail⟩
        · rw [disp_cons,← mul_assoc,T.invol,one_mul]
      · refine ⟨i::j::a,hs.cons_cons i,⟨?_,isChain_cons_cons.mpr ⟨hij,hr.2⟩⟩,rfl⟩
        intro z hz
        rcases mem_cons.mp hz with rfl|hz
        · exact hi
        · exact hr.1 z hz

theorem subsequence {a : List Letter} (ha : Reduced s a) (l : List Letter)
    (hl : disp s l = disp s a) : a <+ l := by
  obtain ⟨b,hb,hr,he⟩ := T.reduce l
  exact T.unique b a hr ha (he.trans hl) ▸ hb

theorem reverse (w : List Letter) : disp s w.reverse = (disp s w)⁻¹ := by
  unfold disp
  rw [map_reverse,prod_reverse_noncomm,map_map]
  congr 2
  exact map_congr_left fun i _ => inv_eq_of_mul_eq_one_right (T.invol i)

theorem return_path {a : List Letter} (ha : Reduced s a) (l : List Letter)
    (hl : disp s l = (disp s a)⁻¹) : a.reverse <+ l := by
  apply T.subsequence _ l (hl.trans (T.reverse a).symm)
  exact ⟨fun i hi => ha.1 i (mem_reverse.mp hi),
    isChain_reverse.mpr (ha.2.imp fun _ _ he => Ne.symm he)⟩

end TreeMarking

def edge (E : Set P) (x y : P) := x⁻¹*y ∈ E ∨ y⁻¹*x ∈ E

theorem inserted {E : Set P} {v x y : P}
    (h : edge (insert v E) x y) (hn : ¬ edge E x y) : x⁻¹*y = v ∨ y⁻¹*x = v := by
  simp only [edge, Set.mem_insert_iff] at h hn
  rcases h with (he|he)|(he|he)
  · exact Or.inl he
  · exact (hn (Or.inl he)).elim
  · exact Or.inr he
  · exact (hn (Or.inr he)).elim

end SpectralRadii
