module

public import Proofs.FreeLane

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset

/-- Coordinate of nearest point on a geodesic in the free tree. -/
def along : List Tag → List Tag → ℕ
  | [], _ => 0
  | _::_, [] => 0
  | a::w, b::p => if a = b then along w p + 1 else 0

def aligned (w p : List Tag) := w.take p.length = p

lemma along_self (w : List Tag) : along w w = w.length := by
  induction w <;> simp [along, *]
lemma along_nil (w : List Tag) : along w [] = 0 := by cases w <;> rfl
lemma along_le (w p) : along w p ≤ w.length := by
  induction w generalizing p with
  | nil => simp [along]
  | cons a w ih =>
    cases p <;> simp only [along,List.length_cons]
    · omega
    split
    · exact Nat.succ_le_succ (ih _)
    omega

lemma along_push (w p : List Tag) (a : Tag) :
    along w (p++[a]) = along w p ∨
      (along w (p++[a]) = along w p + 1 ∧ aligned w p ∧ aligned w (p++[a])) := by
  induction w generalizing p with
  | nil => left; rfl
  | cons b w ih =>
    cases p with
    | nil =>
      by_cases e : b = a
      · right; simp [along,aligned,e,along_nil]
      left; simp [along,e]
    | cons c p =>
      by_cases e : b = c
      · subst c
        rcases ih p with h|⟨h,i,j⟩
        · left; simp [along,h]
        right; simp [along,h,aligned] at *
        exact ⟨i,j⟩
      left; simp [along,e]

def axis (w : List Color) (p : X) := aligned (line w) p.toWord

def point (w : List Color) (i : ℕ) := FreeGroup.mk ((line w).take i)
def segment (w : List Color) := (range (w.length+1)).image (point w)
lemma point_eq {w : List Color} {p : X} (h : axis w p) : point w p.toWord.length = p := by
  unfold axis aligned at h
  rw [point,h,FreeGroup.mk_toWord]
lemma segment_mem {w : List Color} {p : X} (h : axis w p) : p ∈ segment w := by
  refine mem_image.mpr ⟨_,mem_range.mpr ?_,point_eq h⟩
  have t := congrArg List.length (show (line w).take p.toWord.length = p.toWord from h)
  simp [line] at t
  omega

lemma segment_card (w) : (segment w).card ≤ w.length+1 :=
  card_image_le.trans (card_range _).le

def hit (w : List Color) (p : X) : Letter → ℕ
  | none => 0
  | some i => if axis w p ∧ axis w (p*unit i) then 1 else 0
def coord (w : List Color) (p : X) := (along (line w) p.toWord : ℤ)
lemma coord_range (w p) : 0 ≤ coord w p ∧ coord w p ≤ w.length := by
  exact ⟨by unfold coord; positivity,by simpa [coord,line] using along_le (line w) p.toWord⟩
@[simp] lemma coord_zero (w) : coord w 1 = 0 := by simp [coord,along_nil]
@[simp] lemma coord_end (w) : coord w (key w) = w.length := by
  rw [coord,word_key,along_self,line,List.length_map]

lemma coord_step (w p i) : |coord w (p*step i) - coord w p| ≤ (hit w p i : ℤ) := by
  cases i with
  | none => simp [step,hit]
  | some i =>
    have e (x : List Tag) (a : Tag) :
        |(along (line w) (x++[a]) : ℤ) - along (line w) x| ≤
          ((if aligned (line w) x ∧ aligned (line w) (x++[a]) then 1 else 0 : ℕ):ℤ) := by
      rcases along_push (line w) x a with h|⟨h,t,u⟩
      · rw [h,sub_self,abs_zero]; positivity
      simp [h,t,u]
    simp only [step,hit,coord,axis,edge_word]
    split
    next h =>
      have q := e p.toWord.dropLast (i.2,!i.1)
      have a : p.toWord.dropLast ++ [(i.2,!i.1)] = p.toWord := by
        exact List.dropLast_append_getLast? _ h
      rw [a,abs_sub_comm] at q
      simpa only [and_comm] using q
    exact e _ _

def neighbors (w : List Color) (p : X) :=
  univ.filter (fun i : Edge => axis w (p*unit i))

lemma neighbor_count (w : List Color) (p : X) :
    (neighbors w p).card ≤ if axis w p then 2 else 1 := by
  let L := p.toWord.length
  let S : Finset X := if axis w p then {point w (L-1), point w (L+1)} else {point w (L-1)}
  have sub : ∀ i ∈ neighbors w p, p*unit i ∈ S := by
    intro i hi
    have q := (mem_filter.mp hi).2
    rw [← point_eq q,edge_word]
    split
    · rw [List.length_dropLast]
      unfold S L; split <;> simp
    next e =>
      have h : axis w p := by
        have a := (show aligned (line w) (p*unit i).toWord from q)
        rw [edge_word,ite_eq_right e] at a
        unfold aligned at a
        have t := congrArg (List.take L) a
        unfold L at t
        simpa [List.take_take,axis,aligned] using t
      simp [S,h,L]
  refine (card_le_card_of_injOn (fun i => p*unit i) (fun _ h => sub _ h)
    (fun _ _ _ _ h => edge_inj (mul_left_cancel h))).trans ?_
  unfold S
  split
  · exact (card_insert_le ..).trans (by simp)
  simp

end Cheeger.Speed.Mini
